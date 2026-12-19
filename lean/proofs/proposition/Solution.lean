import Mathlib
import Target
open Pointwise

lemma ns_mem (n : ℕ) (A : Finset ℤ) (x : ℤ) :
    x ∈ nsmulRec n A ↔ ∃ f : ℕ → ℤ, (∀ i < n, f i ∈ A) ∧ ∑ i ∈ Finset.range n, f i = x := by
  induction n generalizing x with
  | zero =>
    simp only [nsmulRec, Finset.range_zero, Finset.sum_empty]
    constructor
    · intro hx
      have : x = 0 := by simpa using hx
      exact ⟨fun _ => 0, by simp, by simp [this]⟩
    · rintro ⟨f, _, hs⟩
      simp [← hs]
  | succ n ih =>
    simp only [nsmulRec]
    rw [Finset.mem_add]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      obtain ⟨f, hf, hs⟩ := (ih y).1 hy
      refine ⟨Function.update f n a, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [Function.update_of_ne (by omega)]; exact hf i h
        · subst h; rw [Function.update_self]; exact ha
      · rw [Finset.sum_range_succ]
        have : ∑ i ∈ Finset.range n, Function.update f n a i = ∑ i ∈ Finset.range n, f i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Function.update_of_ne (by simp at hi; omega)]
        rw [this, Function.update_self, hs]
    · rintro ⟨f, hf, hs⟩
      refine ⟨∑ i ∈ Finset.range n, f i, (ih _).2 ⟨f, fun i hi => hf i (by omega), rfl⟩, f n, hf n (by omega), ?_⟩
      rw [← hs, Finset.sum_range_succ]


lemma ns_shift (n : ℕ) (A : Finset ℤ) (c : ℤ) :
    nsmulRec n (A.image (· + c)) = (nsmulRec n A).image (· + n * c) := by
  ext x
  simp only [Finset.mem_image]
  simp only [ns_mem]
  constructor
  · rintro ⟨f, hf, hs⟩
    have hf' : ∀ i, ∃ g, i < n → g ∈ A ∧ g + c = f i := by
      intro i
      by_cases hi : i < n
      · obtain ⟨g, hg, hgf⟩ := Finset.mem_image.1 (hf i hi)
        exact ⟨g, fun _ => ⟨hg, hgf⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose g hg using hf'
    refine ⟨∑ i ∈ Finset.range n, g i, ⟨g, fun i hi => (hg i hi).1, rfl⟩, ?_⟩
    rw [← hs]
    have : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, (g i + c) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact ((hg i (Finset.mem_range.1 hi)).2).symm
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rintro ⟨y, ⟨f, hf, hs⟩, rfl⟩
    refine ⟨fun i => f i + c, ?_, ?_⟩
    · intro i hi
      exact Finset.mem_image.2 ⟨f i, hf i hi, rfl⟩
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs]

def nsDelta (h : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (h + 1)) ×ˢ (Finset.range (h + 1)) ×ˢ (Finset.range (h + 1))).filter
    (fun c => c.1 + c.2.1 + c.2.2 ≤ h)

def nsEv (a b d : ℤ) (c : ℕ × ℕ × ℕ) : ℤ := (c.1 : ℤ) * a + (c.2.1 : ℤ) * b + (c.2.2 : ℤ) * d

lemma nsDelta_mem (h : ℕ) (c : ℕ × ℕ × ℕ) :
    c ∈ nsDelta h ↔ c.1 ≤ h ∧ c.2.1 ≤ h ∧ c.2.2 ≤ h ∧ c.1 + c.2.1 + c.2.2 ≤ h := by
  simp [nsDelta, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, and_assoc]


lemma ns_image_form (h : ℕ) (a b d : ℤ) :
    nsmulRec h ({0, a, b, d} : Finset ℤ) = (nsDelta h).image (nsEv a b d) := by
  induction h with
  | zero =>
    ext x
    simp only [nsmulRec, Finset.mem_image]
    constructor
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      refine ⟨(0, 0, 0), ?_, ?_⟩
      · simp [nsDelta]
      · simp [nsEv, hx0]
    · rintro ⟨c, hc, rfl⟩
      have : c.1 + c.2.1 + c.2.2 ≤ 0 := ((nsDelta_mem 0 c).1 hc).2.2.2
      have h1 : c.1 = 0 := by omega
      have h2 : c.2.1 = 0 := by omega
      have h3 : c.2.2 = 0 := by omega
      simp [nsEv, h1, h2, h3]
  | succ h ih =>
    have h0 : (0 : ℤ) ∈ ({0, a, b, d} : Finset ℤ) := by simp
    ext x
    simp only [nsmulRec, Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [ih, Finset.mem_image] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      obtain ⟨h1, h2, h3, h4⟩ := (nsDelta_mem h c).1 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨c, (nsDelta_mem _ _).2 ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        simp [nsEv]
      · refine ⟨(c.1 + 1, c.2.1, c.2.2), (nsDelta_mem _ _).2 ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
        simp [nsEv]; ring
      · refine ⟨(c.1, c.2.1 + 1, c.2.2), (nsDelta_mem _ _).2 ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
        simp [nsEv]; ring
      · refine ⟨(c.1, c.2.1, c.2.2 + 1), (nsDelta_mem _ _).2 ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ?_⟩
        simp [nsEv]; ring
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (nsDelta_mem (h + 1) c).1 hc
      by_cases hz : c.1 + c.2.1 + c.2.2 ≤ h
      · refine ⟨nsEv a b d c, ?_, 0, h0, by simp⟩
        rw [ih, Finset.mem_image]
        exact ⟨c, (nsDelta_mem h c).2 ⟨by omega, by omega, by omega, hz⟩, rfl⟩
      · -- some coordinate positive, subtract
        rcases Nat.eq_zero_or_pos c.1 with hc1 | hc1
        · rcases Nat.eq_zero_or_pos c.2.1 with hc2 | hc2
          · have hc3 : 0 < c.2.2 := by omega
            refine ⟨nsEv a b d (c.1, c.2.1, c.2.2 - 1), ?_, d, by simp, ?_⟩
            · rw [ih, Finset.mem_image]
              refine ⟨(c.1, c.2.1, c.2.2 - 1), (nsDelta_mem h _).2 ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, rfl⟩
            · simp [nsEv]; push_cast [Nat.cast_sub (by omega : 1 ≤ c.2.2)]; ring
          · refine ⟨nsEv a b d (c.1, c.2.1 - 1, c.2.2), ?_, b, by simp, ?_⟩
            · rw [ih, Finset.mem_image]
              refine ⟨(c.1, c.2.1 - 1, c.2.2), (nsDelta_mem h _).2 ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, rfl⟩
            · simp [nsEv]; push_cast [Nat.cast_sub (by omega : 1 ≤ c.2.1)]; ring
        · refine ⟨nsEv a b d (c.1 - 1, c.2.1, c.2.2), ?_, a, by simp, ?_⟩
          · rw [ih, Finset.mem_image]
            refine ⟨(c.1 - 1, c.2.1, c.2.2), (nsDelta_mem h _).2 ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, rfl⟩
          · simp [nsEv]; push_cast [Nat.cast_sub (by omega : 1 ≤ c.1)]; ring


lemma ns_card_image_eq {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℤ)
    (hfg : ∀ x ∈ s, ∀ y ∈ s, (f x = f y ↔ g x = g y)) :
    (s.image f).card = (s.image g).card := by
  classical
  have fiber : ∀ (f : α → ℤ), (s.image f).card =
      (s.image (fun x => s.filter (fun y => f x = f y))).card := by
    intro f
    symm
    rw [show (fun x => s.filter (fun y => f x = f y)) = (fun v => s.filter (fun y => v = f y)) ∘ f from rfl, ← Finset.image_image]
    apply Finset.card_image_of_injOn
    intro v hv w hw hxy
    simp only [Finset.mem_coe] at hv hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have hx' : x ∈ s.filter (fun y => f x = f y) := by simp [hx]
    rw [show s.filter (fun y => f x = f y) = s.filter (fun y => w = f y) from hxy] at hx'
    exact ((Finset.mem_filter.1 hx').2).symm
  rw [fiber f, fiber g]
  congr 1
  apply Finset.image_congr
  intro x hx
  simp only [Finset.mem_coe] at hx
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩; exact ⟨hy, (hfg x hx y hy).1 h⟩
  · rintro ⟨hy, h⟩; exact ⟨hy, (hfg x hx y hy).2 h⟩

def nsD (h : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((nsDelta h) ×ˢ (nsDelta h)).image
    (fun p => ((p.1.1 : ℤ) - p.2.1, (p.1.2.1 : ℤ) - p.2.2.1, (p.1.2.2 : ℤ) - p.2.2.2))

def nsDot (y : ℤ × ℤ × ℤ) (a b c : ℤ) : ℤ := y.1 * a + y.2.1 * b + y.2.2 * c

lemma nsEv_eq_iff (a b c : ℤ) (p q : ℕ × ℕ × ℕ) :
    nsEv a b c p = nsEv a b c q ↔
      nsDot ((p.1 : ℤ) - q.1, (p.2.1 : ℤ) - q.2.1, (p.2.2 : ℤ) - q.2.2) a b c = 0 := by
  simp only [nsEv, nsDot]; constructor <;> intro h <;> linarith

lemma nsD_bound (h : ℕ) (y : ℤ × ℤ × ℤ) (hy : y ∈ nsD h) :
    |y.1| ≤ h ∧ |y.2.1| ≤ h ∧ |y.2.2| ≤ h := by
  simp only [nsD, Finset.mem_image, Finset.mem_product] at hy
  obtain ⟨p, ⟨hp, hq⟩, rfl⟩ := hy
  obtain ⟨a1, a2, a3, a4⟩ := (nsDelta_mem h _).1 hp
  obtain ⟨b1, b2, b3, b4⟩ := (nsDelta_mem h _).1 hq
  simp only
  refine ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

lemma nsD_card (h : ℕ) : (nsD h).card ≤ (2 * h + 1) ^ 3 := by
  have hsub : nsD h ⊆ (Finset.Icc (-(h : ℤ)) h) ×ˢ (Finset.Icc (-(h : ℤ)) h) ×ˢ (Finset.Icc (-(h : ℤ)) h) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := nsD_bound h y hy
    simp only [Finset.mem_product, Finset.mem_Icc]
    rw [abs_le] at h1 h2 h3
    exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩, h3.1, h3.2⟩
  have := Finset.card_le_card hsub
  simp only [Finset.card_product, Int.card_Icc] at this
  have hc : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [hc] at this
  calc (nsD h).card ≤ (2 * h + 1) * ((2 * h + 1) * (2 * h + 1)) := this
    _ = (2 * h + 1) ^ 3 := by ring


lemma ns_base_nat (B x1 x2 x3 y1 y2 y3 : ℕ) (hB : 0 < B) (hx1 : x1 < B) (hx2 : x2 < B)
    (hy1 : y1 < B) (hy2 : y2 < B)
    (he : x1 + x2 * B + x3 * B ^ 2 = y1 + y2 * B + y3 * B ^ 2) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 := by
  have e1 : x1 + B * (x2 + x3 * B) = y1 + B * (y2 + y3 * B) := by linear_combination he
  have m1 : x1 = y1 := by
    have := congrArg (· % B) e1
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] using this
  have e2 : x2 + x3 * B = y2 + y3 * B := by
    rw [m1] at e1
    exact Nat.eq_of_mul_eq_mul_left hB (by omega)
  have m2 : x2 = y2 := by
    have := congrArg (· % B) e2
    simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] using this
  have m3 : x3 = y3 := by
    rw [m2] at e2
    have : x3 * B = y3 * B := by omega
    exact Nat.eq_of_mul_eq_mul_right hB this
  exact ⟨m1, m2, m3⟩

lemma ns_base_inj (h : ℕ) (p q : ℕ × ℕ × ℕ) (hp : p ∈ nsDelta h) (hq : q ∈ nsDelta h)
    (he : nsEv 1 ((h : ℤ) + 1) (((h : ℤ) + 1) ^ 2) p = nsEv 1 ((h : ℤ) + 1) (((h : ℤ) + 1) ^ 2) q) :
    p = q := by
  obtain ⟨p1, p2, p3, ps⟩ := (nsDelta_mem h p).1 hp
  obtain ⟨q1, q2, q3, qs⟩ := (nsDelta_mem h q).1 hq
  simp only [nsEv] at he
  have heN : p.1 + p.2.1 * (h + 1) + p.2.2 * (h + 1) ^ 2 = q.1 + q.2.1 * (h + 1) + q.2.2 * (h + 1) ^ 2 := by
    have : ((p.1 + p.2.1 * (h + 1) + p.2.2 * (h + 1) ^ 2 : ℕ) : ℤ) =
        ((q.1 + q.2.1 * (h + 1) + q.2.2 * (h + 1) ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨e1, e2, e3⟩ := ns_base_nat (h + 1) _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) heN
  exact Prod.ext e1 (Prod.ext e2 e3)

lemma ns_card_transfer (h : ℕ) (a b c a' b' c' : ℤ)
    (hk : ∀ y ∈ nsD h, (nsDot y a b c = 0 ↔ nsDot y a' b' c' = 0)) :
    (nsmulRec h ({0, a, b, c} : Finset ℤ)).card = (nsmulRec h ({0, a', b', c'} : Finset ℤ)).card := by
  rw [ns_image_form, ns_image_form]
  apply ns_card_image_eq
  intro p hp q hq
  rw [nsEv_eq_iff, nsEv_eq_iff]
  apply hk
  simp only [nsD, Finset.mem_image, Finset.mem_product]
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- Main reduction: if a bounded normalized triple has the same kernel on nsD h, done. -/
lemma ns_reduce (h : ℕ) (a b c : ℤ) (a' b' c' : ℤ)
    (ha' : 1 ≤ a') (hc' : c' ≤ 256 * (h : ℤ) ^ 3)
    (hab : a' < b') (hbc : b' < c')
    (hk : ∀ y ∈ nsD h, (nsDot y a b c = 0 ↔ nsDot y a' b' c' = 0)) :
    (nsmulRec h ({0, a, b, c} : Finset ℤ)).card ∈ nathansonBoundedFourIntegerCounts h := by
  rw [ns_card_transfer h a b c a' b' c' hk]
  simp only [nathansonBoundedFourIntegerCounts, Finset.mem_image]
  refine ⟨{a', b', c'}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc]
      rcases hx with rfl | rfl | rfl <;> omega
    · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega)]
      simp
  · rfl

lemma ns_card_shift (n : ℕ) (A : Finset ℤ) (c : ℤ) :
    (nsmulRec n (A.image (· + c))).card = (nsmulRec n A).card := by
  rw [ns_shift]
  exact Finset.card_image_of_injective _ (add_left_injective _)

lemma ns_normalize (A : Finset ℤ) (hA : A.card = 4) :
    ∃ a b c : ℤ, 0 < a ∧ a < b ∧ b < c ∧
      ∀ n : ℕ, (nsmulRec n A).card = (nsmulRec n ({0, a, b, c} : Finset ℤ)).card := by
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  set m := A.min' hne with hm
  set B := A.image (· + (-m)) with hB
  have hcardB : B.card = 4 := by
    rw [hB, Finset.card_image_of_injective _ (add_left_injective _)]; exact hA
  have h0 : (0 : ℤ) ∈ B := by
    rw [hB, Finset.mem_image]
    exact ⟨m, A.min'_mem hne, by ring⟩
  have hpos : ∀ x ∈ B, 0 ≤ x := by
    intro x hx
    rw [hB, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := A.min'_le y hy
    omega
  have hshift : ∀ n, (nsmulRec n B).card = (nsmulRec n A).card := fun n => ns_card_shift n A (-m)
  set T := B.erase 0 with hT
  have hTcard : T.card = 3 := by rw [hT, Finset.card_erase_of_mem h0]; omega
  have hTpos : ∀ x ∈ T, 0 < x := by
    intro x hx
    rw [hT, Finset.mem_erase] at hx
    have := hpos x hx.2
    omega
  set L := T.sort (· ≤ ·) with hL
  have hLlen : L.length = 3 := by rw [hL, Finset.length_sort]; exact hTcard
  have hLsorted : L.SortedLT := by rw [hL]; exact Finset.sortedLT_sort T
  have hLmem : ∀ x, x ∈ L ↔ x ∈ T := by intro x; rw [hL]; exact Finset.mem_sort _
  obtain ⟨a, b, c, hLabc⟩ : ∃ a b c, L = [a, b, c] := by
    match hL' : L with
    | [a, b, c] => exact ⟨a, b, c, rfl⟩
    | [] => simp [hL'] at hLlen
    | [_] => simp [hL'] at hLlen
    | [_, _] => simp [hL'] at hLlen
    | _ :: _ :: _ :: _ :: _ => simp [hL'] at hLlen
  have hab : a < b := by
    have := hLsorted; rw [hLabc] at this
    exact (List.sortedLT_iff_pairwise.1 this).rel_get_of_lt (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) (by simp)
  have hbc : b < c := by
    have := hLsorted; rw [hLabc] at this
    exact (List.sortedLT_iff_pairwise.1 this).rel_get_of_lt (a := ⟨1, by simp⟩) (b := ⟨2, by simp⟩) (by simp)
  have haT : a ∈ T := (hLmem a).1 (by rw [hLabc]; simp)
  have hbT : b ∈ T := (hLmem b).1 (by rw [hLabc]; simp)
  have hcT : c ∈ T := (hLmem c).1 (by rw [hLabc]; simp)
  have ha0 : 0 < a := hTpos a haT
  have hBeq : B = {0, a, b, c} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxT : x ∈ T := by rw [hT]; exact Finset.mem_erase.2 ⟨hx0, hx⟩
        have hxL : x ∈ L := (hLmem x).2 hxT
        rw [hLabc] at hxL
        simp at hxL
        simp [hxL]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0
      · exact (Finset.mem_erase.1 haT).2
      · exact (Finset.mem_erase.1 hbT).2
      · exact (Finset.mem_erase.1 hcT).2
  refine ⟨a, b, c, ha0, hab, hbc, fun n => ?_⟩
  rw [← hshift n, hBeq]

lemma ns_case0 (h : ℕ) (hh : 0 < h) (a b c : ℤ)
    (hE : ∀ y ∈ nsD h, nsDot y a b c = 0 → y = (0, 0, 0)) :
    (nsmulRec h ({0, a, b, c} : Finset ℤ)).card ∈ nathansonBoundedFourIntegerCounts h := by
  set B : ℤ := (h : ℤ) + 1 with hB
  apply ns_reduce h a b c 1 B (B ^ 2)
  · omega
  · have h1 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    have e : B ^ 2 = (h : ℤ) ^ 2 + 2 * h + 1 := by rw [hB]; ring
    have h2 : (h : ℤ) ≤ (h : ℤ) ^ 2 := by nlinarith
    have h3 : (h : ℤ) ^ 2 ≤ (h : ℤ) ^ 3 := by nlinarith
    rw [e]; nlinarith
  · have h1 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    rw [hB]; linarith
  · nlinarith [show (1 : ℤ) ≤ h by exact_mod_cast hh]
  · intro y hy
    constructor
    · intro hy0
      rw [hE y hy hy0]; simp [nsDot]
    · intro hy0
      -- y is a difference, and eval agrees, so the two points agree
      simp only [nsD, Finset.mem_image, Finset.mem_product] at hy
      obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hy
      have hev : nsEv 1 B (B ^ 2) p = nsEv 1 B (B ^ 2) q := (nsEv_eq_iff _ _ _ p q).2 hy0
      have hpq : p = q := ns_base_inj h p q hp hq hev
      subst hpq
      simp [nsDot]

def nsCross (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2, x.1 * y.2.1 - x.2.1 * y.1)

lemma ns_cross_parallel (x y : ℤ × ℤ × ℤ) (a b c : ℤ)
    (hx : nsDot x a b c = 0) (hy : nsDot y a b c = 0) (z : ℤ × ℤ × ℤ) :
    nsDot z (nsCross x y).1 (nsCross x y).2.1 (nsCross x y).2.2 * a =
      nsDot z a b c * (nsCross x y).1 := by
  simp only [nsDot, nsCross] at hx hy ⊢
  have hx' : x.1 * a = -(x.2.1 * b) - x.2.2 * c := by linarith
  have hy' : y.1 * a = -(y.2.1 * b) - y.2.2 * c := by linarith
  have goal_eq : (z.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) + z.2.1 * (x.2.2 * y.1 - x.1 * y.2.2) +
      z.2.2 * (x.1 * y.2.1 - x.2.1 * y.1)) * a - (z.1 * a + z.2.1 * b + z.2.2 * c) * (x.2.1 * y.2.2 - x.2.2 * y.2.1)
      = -((x.2.1 * z.2.2 - x.2.2 * z.2.1) * (y.1 * a - (-(y.2.1 * b) - y.2.2 * c)) +
        (y.2.2 * z.2.1 - y.2.1 * z.2.2) * (x.1 * a - (-(x.2.1 * b) - x.2.2 * c))) := by ring
  rw [hx', hy'] at goal_eq
  linarith [goal_eq]

lemma ns_neg_mem_D (h : ℕ) (y : ℤ × ℤ × ℤ) (hy : y ∈ nsD h) : (-y.1, -y.2.1, -y.2.2) ∈ nsD h := by
  simp only [nsD, Finset.mem_image, Finset.mem_product] at hy ⊢
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hy
  exact ⟨(q, p), ⟨hq, hp⟩, by simp⟩

lemma ns_case2 (h : ℕ) (hh : 0 < h) (a b c : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (x y : ℤ × ℤ × ℤ) (hx : x ∈ nsD h) (hy : y ∈ nsD h)
    (hx0 : nsDot x a b c = 0) (hy0 : nsDot y a b c = 0) (hxy : nsCross x y ≠ (0, 0, 0)) :
    (nsmulRec h ({0, a, b, c} : Finset ℤ)).card ∈ nathansonBoundedFourIntegerCounts h := by
  set v := nsCross x y with hv
  have par := ns_cross_parallel x y a b c hx0 hy0
  have e1 : v.1 * a = a * v.1 := by have := par (1, 0, 0); simp [nsDot] at this; linarith
  have e2 : v.2.1 * a = b * v.1 := by have := par (0, 1, 0); simp [nsDot] at this; linarith
  have e3 : v.2.2 * a = c * v.1 := by have := par (0, 0, 1); simp [nsDot] at this; linarith
  have hv1 : v.1 ≠ 0 := by
    intro h1
    have h2 : v.2.1 = 0 := by
      have : v.2.1 * a = 0 := by rw [e2, h1]; ring
      exact (mul_eq_zero.1 this).resolve_right (by omega)
    have h3 : v.2.2 = 0 := by
      have : v.2.2 * a = 0 := by rw [e3, h1]; ring
      exact (mul_eq_zero.1 this).resolve_right (by omega)
    exact hxy (Prod.ext h1 (Prod.ext h2 h3))
  -- choose sign
  obtain ⟨w, hw1, hwpar, hwbd⟩ : ∃ w : ℤ × ℤ × ℤ, 0 < w.1 ∧
      (∀ z : ℤ × ℤ × ℤ, nsDot z w.1 w.2.1 w.2.2 * a = nsDot z a b c * w.1) ∧
      (|w.1| ≤ 2 * (h : ℤ) ^ 2 ∧ |w.2.1| ≤ 2 * (h : ℤ) ^ 2 ∧ |w.2.2| ≤ 2 * (h : ℤ) ^ 2) := by
    have bound : ∀ (x y : ℤ × ℤ × ℤ), x ∈ nsD h → y ∈ nsD h →
        |(nsCross x y).1| ≤ 2 * (h : ℤ) ^ 2 ∧ |(nsCross x y).2.1| ≤ 2 * (h : ℤ) ^ 2 ∧
          |(nsCross x y).2.2| ≤ 2 * (h : ℤ) ^ 2 := by
      intro x y hx hy
      obtain ⟨x1, x2, x3⟩ := nsD_bound h x hx
      obtain ⟨y1, y2, y3⟩ := nsD_bound h y hy
      simp only [nsCross]
      have hH : (0 : ℤ) ≤ h := by positivity
      refine ⟨?_, ?_, ?_⟩
      · calc |x.2.1 * y.2.2 - x.2.2 * y.2.1| ≤ |x.2.1 * y.2.2| + |x.2.2 * y.2.1| := abs_sub _ _
          _ = |x.2.1| * |y.2.2| + |x.2.2| * |y.2.1| := by rw [abs_mul, abs_mul]
          _ ≤ (h : ℤ) * h + h * h := by gcongr
          _ = 2 * (h : ℤ) ^ 2 := by ring
      · calc |x.2.2 * y.1 - x.1 * y.2.2| ≤ |x.2.2 * y.1| + |x.1 * y.2.2| := abs_sub _ _
          _ = |x.2.2| * |y.1| + |x.1| * |y.2.2| := by rw [abs_mul, abs_mul]
          _ ≤ (h : ℤ) * h + h * h := by gcongr
          _ = 2 * (h : ℤ) ^ 2 := by ring
      · calc |x.1 * y.2.1 - x.2.1 * y.1| ≤ |x.1 * y.2.1| + |x.2.1 * y.1| := abs_sub _ _
          _ = |x.1| * |y.2.1| + |x.2.1| * |y.1| := by rw [abs_mul, abs_mul]
          _ ≤ (h : ℤ) * h + h * h := by gcongr
          _ = 2 * (h : ℤ) ^ 2 := by ring
    rcases lt_or_gt_of_ne hv1 with hneg | hpos
    · refine ⟨(-v.1, -v.2.1, -v.2.2), by simp; omega, ?_, ?_⟩
      · intro z
        have := par z
        simp only [nsDot] at this ⊢
        linarith
      · have := bound x y hx hy
        rw [← hv] at this
        simpa [abs_neg] using this
    · exact ⟨v, hpos, par, by rw [hv]; exact bound x y hx hy⟩
  obtain ⟨hw1b, hw2b, hw3b⟩ := hwbd
  have f2 : w.2.1 * a = b * w.1 := by have := hwpar (0, 1, 0); simp [nsDot] at this; linarith
  have f3 : w.2.2 * a = c * w.1 := by have := hwpar (0, 0, 1); simp [nsDot] at this; linarith
  have hw12 : w.1 < w.2.1 := by nlinarith
  have hw23 : w.2.1 < w.2.2 := by nlinarith
  apply ns_reduce h a b c w.1 w.2.1 w.2.2
  · omega
  · have h1 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    have h2 : (h : ℤ) ^ 2 ≤ (h : ℤ) ^ 3 := by nlinarith
    have := abs_le.1 hw3b
    nlinarith [this.2]
  · exact hw12
  · exact hw23
  · intro z hz
    have := hwpar z
    constructor
    · intro h0; rw [h0, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (by omega)
    · intro h0; rw [h0, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (by omega)

def nsS (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => Nat.Coprime p.1 p.2)

lemma ns_not_coprime_dvd (s t : ℕ) (hs : 1 ≤ s) (h : ¬ Nat.Coprime s t) : ∃ d, 2 ≤ d ∧ d ∣ s ∧ d ∣ t := by
  have hg : 1 < Nat.gcd s t := by
    have : Nat.gcd s t ≠ 1 := h
    have h0 : Nat.gcd s t ≠ 0 := by
      intro h0
      rw [Nat.gcd_eq_zero_iff] at h0
      omega
    omega
  exact ⟨Nat.gcd s t, hg, Nat.gcd_dvd_left s t, Nat.gcd_dvd_right s t⟩

lemma ns_count_multiples (M d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun s => d ∣ s)).card ≤ M / d := by
  have : ((Finset.Icc 1 M).filter (fun s => d ∣ s)).card ≤ (Finset.Icc 1 (M / d)).card := by
    apply Finset.card_le_card_of_injOn (fun s => s / d)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      obtain ⟨⟨hs1, hs2⟩, hdvd⟩ := hs
      refine ⟨?_, Nat.div_le_div_right hs2⟩
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
    · intro s hs t ht hst
      simp only [Finset.mem_coe, Finset.mem_filter] at hs ht
      have hs' : s / d * d = s := Nat.div_mul_cancel hs.2
      have ht' : t / d * d = t := Nat.div_mul_cancel ht.2
      have : s / d = t / d := hst
      rw [← hs', ← ht', this]
  simpa [Nat.card_Icc] using this

lemma ns_S_card (M : ℕ) (hM : 1 ≤ M) : M * M ≤ 4 * (nsS M).card := by
  classical
  set N := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter (fun p => ¬ Nat.Coprime p.1 p.2) with hN
  have hsplit : (nsS M).card + N.card = M * M := by
    rw [nsS, hN, Finset.card_filter_add_card_filter_not]
    simp [Finset.card_product, Nat.card_Icc]
  -- cover N by multiples
  have hcover : N ⊆ (Finset.Icc 2 M).biUnion (fun d =>
      ((Finset.Icc 1 M).filter (fun s => d ∣ s)) ×ˢ ((Finset.Icc 1 M).filter (fun t => d ∣ t))) := by
    intro p hp
    rw [hN, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hnc⟩ := hp
    obtain ⟨d, hd2, hds, hdt⟩ := ns_not_coprime_dvd p.1 p.2 (by have := (Finset.mem_Icc.1 hp1).1; omega) hnc
    have hdM : d ≤ M := le_trans (Nat.le_of_dvd (by simp at hp1; omega) hds) (by simp at hp1; omega)
    rw [Finset.mem_biUnion]
    refine ⟨d, Finset.mem_Icc.2 ⟨hd2, hdM⟩, ?_⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.2 ⟨hp1, hds⟩, Finset.mem_filter.2 ⟨hp2, hdt⟩⟩
  have hNcard : N.card ≤ ∑ d ∈ Finset.Icc 2 M, (M / d) * (M / d) := by
    calc N.card ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ d ∈ Finset.Icc 2 M, (((Finset.Icc 1 M).filter (fun s => d ∣ s)) ×ˢ
            ((Finset.Icc 1 M).filter (fun t => d ∣ t))).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 2 M, (M / d) * (M / d) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.card_product]
        have hd0 : 0 < d := by simp at hd; omega
        exact Nat.mul_le_mul (ns_count_multiples M d hd0) (ns_count_multiples M d hd0)
  have hQ : ∀ d ∈ Finset.Icc 3 M, (((M / d) * (M / d) : ℕ) : ℚ) ≤
      (M : ℚ) ^ 2 * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
    intro d hd
    have hd3 : 3 ≤ d := (Finset.mem_Icc.1 hd).1
    have hd0 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd1 : (0 : ℚ) < (d : ℚ) - 1 := by
      have : (1 : ℚ) < d := by exact_mod_cast (by omega : 1 < d)
      linarith
    have hmul : ((M / d : ℕ) : ℚ) * d ≤ M := by exact_mod_cast Nat.div_mul_le_self M d
    have hq0 : (0 : ℚ) ≤ ((M / d : ℕ) : ℚ) := by positivity
    have hsq : (((M / d : ℕ) : ℚ)) ^ 2 * (d : ℚ) ^ 2 ≤ (M : ℚ) ^ 2 := by
      have := mul_le_mul hmul hmul (by positivity) (by positivity)
      nlinarith
    have hdd : (d : ℚ) * ((d : ℚ) - 1) ≤ (d : ℚ) ^ 2 := by nlinarith
    have hsq2 : (((M / d : ℕ) : ℚ)) ^ 2 * ((d : ℚ) * ((d : ℚ) - 1)) ≤ (M : ℚ) ^ 2 := by
      nlinarith [sq_nonneg (((M / d : ℕ) : ℚ))]
    push_cast
    rw [show (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) = 1 / ((d : ℚ) * ((d : ℚ) - 1)) by field_simp; ring]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have htele : ∀ n : ℕ, 3 ≤ n → ∑ d ∈ Finset.Icc 3 n, (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) = 1 / 2 - 1 / (n : ℚ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h2 : (n : ℚ) + 1 - 1 ≠ 0 := by simp [h1]
      push_cast
      rw [show ((n : ℚ) + 1 - 1) = n by ring]
      field_simp
      ring
  have hsum3 : ((∑ d ∈ Finset.Icc 3 M, (M / d) * (M / d) : ℕ) : ℚ) ≤ (M : ℚ) ^ 2 / 2 := by
    rcases Nat.lt_or_ge M 3 with hM3 | hM3
    · have : Finset.Icc 3 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this]; simp; positivity
    · push_cast
      calc ∑ d ∈ Finset.Icc 3 M, ((M / d : ℕ) : ℚ) * ((M / d : ℕ) : ℚ)
          ≤ ∑ d ∈ Finset.Icc 3 M, (M : ℚ) ^ 2 * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
            apply Finset.sum_le_sum; intro d hd; have := hQ d hd; push_cast at this; exact this
        _ = (M : ℚ) ^ 2 * ∑ d ∈ Finset.Icc 3 M, (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by rw [Finset.mul_sum]
        _ = (M : ℚ) ^ 2 * (1 / 2 - 1 / (M : ℚ)) := by rw [htele M hM3]
        _ ≤ (M : ℚ) ^ 2 / 2 := by
          have : (0 : ℚ) ≤ (M : ℚ) ^ 2 * (1 / (M : ℚ)) := by positivity
          nlinarith
  have hsum2 : ((M / 2) * (M / 2) : ℕ) * 4 ≤ M * M := by
    have h2 : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
    calc (M / 2) * (M / 2) * 4 = (2 * (M / 2)) * (2 * (M / 2)) := by ring
      _ ≤ M * M := Nat.mul_le_mul h2 h2
  have hsplit2 : ∑ d ∈ Finset.Icc 2 M, (M / d) * (M / d) =
      (M / 2) * (M / 2) + ∑ d ∈ Finset.Icc 3 M, (M / d) * (M / d) := by
    rcases Nat.lt_or_ge M 2 with hM2 | hM2
    · have e1 : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      have e2 : Finset.Icc 3 M = ∅ := Finset.Icc_eq_empty (by omega)
      have : M / 2 = 0 := by omega
      rw [e1, e2, this]; simp
    · have hins : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
  have hfinal : 4 * N.card ≤ 3 * (M * M) := by
    have h1 : (N.card : ℚ) ≤ ((∑ d ∈ Finset.Icc 2 M, (M / d) * (M / d) : ℕ) : ℚ) := by exact_mod_cast hNcard
    have h2 : (4 : ℚ) * ((M / 2) * (M / 2) : ℕ) ≤ (M * M : ℕ) := by exact_mod_cast (by linarith [hsum2] : 4 * ((M / 2) * (M / 2)) ≤ M * M)
    rw [hsplit2] at h1
    push_cast at h1 h2 hsum3 ⊢
    have hsq : (↑M : ℚ) ^ 2 = ↑M * ↑M := by ring
    rw [hsq] at hsum3
    have hgoal : (4 : ℚ) * N.card ≤ 3 * (↑M * ↑M) := by linarith
    exact_mod_cast hgoal
  have hfin := hfinal
  omega

lemma ns_cross_zero_dot (x y : ℤ × ℤ × ℤ) (hx : x ≠ (0, 0, 0)) (hc : nsCross x y = (0, 0, 0))
    (w : ℤ × ℤ × ℤ) (hw : nsDot x w.1 w.2.1 w.2.2 = 0) : nsDot y w.1 w.2.1 w.2.2 = 0 := by
  simp only [nsCross, Prod.mk.injEq] at hc
  simp only [nsDot] at hw ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  by_cases h1 : x.1 = 0
  · by_cases h2 : x.2.1 = 0
    · have h3 : x.2.2 ≠ 0 := by
        intro h3; exact hx (Prod.ext h1 (Prod.ext h2 h3))
      -- y.1 = y.2.1 = 0 up to multiples
      have hy1 : x.2.2 * y.1 = 0 := by rw [h1] at c2; linarith [c2]
      have hy2 : x.2.2 * y.2.1 = 0 := by rw [h2] at c1; linarith [c1]
      have hy1' : y.1 = 0 := (mul_eq_zero.1 hy1).resolve_left h3
      have hy2' : y.2.1 = 0 := (mul_eq_zero.1 hy2).resolve_left h3
      have hw3 : w.2.2 = 0 := by
        have : x.2.2 * w.2.2 = 0 := by rw [h1, h2] at hw; linarith
        exact (mul_eq_zero.1 this).resolve_left h3
      rw [hy1', hy2', hw3]; ring
    · -- eliminate
      have hy1 : y.1 = 0 := by
        rw [h1] at c3
        have : x.2.1 * y.1 = 0 := by linarith [c3]
        exact (mul_eq_zero.1 this).resolve_left h2
      have key : x.2.1 * y.2.2 = x.2.2 * y.2.1 := by linarith [c1]
      have hw' : x.2.1 * w.2.1 + x.2.2 * w.2.2 = 0 := by rw [h1] at hw; linarith
      rw [hy1]
      have key2 : x.2.1 * (0 * w.1 + y.2.1 * w.2.1 + y.2.2 * w.2.2) = 0 := by
        linear_combination w.2.2 * key + y.2.1 * hw'
      exact (mul_eq_zero.1 key2).resolve_left h2
  · have key : x.1 * (y.1 * w.1 + y.2.1 * w.2.1 + y.2.2 * w.2.2) = y.1 * (x.1 * w.1 + x.2.1 * w.2.1 + x.2.2 * w.2.2) := by
      linear_combination w.2.1 * c3 + w.2.2 * (-c2)
    rw [hw, mul_zero] at key
    exact (mul_eq_zero.1 key).resolve_left h1

/-- Gap parametrization for the rank-one case. -/
def nsPar (u1 u2 u3 : ℤ) (s t : ℕ) : ℤ × ℤ × ℤ :=
  if u3 = 0 then
    (if 0 < u1 then (-u2) * s else u2 * s, if 0 < u1 then u1 * s else (-u1) * s, t)
  else if u2 = 0 then
    (if 0 < u1 then (-u3) * s else u3 * s, t, if 0 < u1 then u1 * s else (-u1) * s)
  else if u1 = 0 then
    (t, if 0 < u2 then (-u3) * s else u3 * s, if 0 < u2 then u2 * s else (-u2) * s)
  else if 0 < u1 then
    (if 0 < u2 then (-u3) * s else if 0 < u3 then (-u2) * s else (-u2) * s + (-u3) * t,
     if 0 < u2 then (-u3) * t else if 0 < u3 then u1 * s + u3 * t else u1 * s,
     if 0 < u2 then u1 * s + u2 * t else if 0 < u3 then (-u2) * t else u1 * t)
  else
    (if 0 < u2 then (if 0 < u3 then u2 * s + u3 * t else u2 * s) else u3 * s,
     if 0 < u2 then (if 0 < u3 then (-u1) * s else (-u1) * s + (-u3) * t) else u3 * t,
     if 0 < u2 then (if 0 < u3 then (-u1) * t else u2 * t) else (-u1) * s + (-u2) * t)

lemma ns_u_bound (h : ℕ) (x : ℤ × ℤ × ℤ) (hx : x ∈ nsD h) :
    |x.1 + x.2.1 + x.2.2| ≤ h ∧ |x.2.1 + x.2.2| ≤ 2 * h ∧ |x.2.2| ≤ h := by
  simp only [nsD, Finset.mem_image, Finset.mem_product] at hx
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hx
  obtain ⟨a1, a2, a3, a4⟩ := (nsDelta_mem h _).1 hp
  obtain ⟨b1, b2, b3, b4⟩ := (nsDelta_mem h _).1 hq
  obtain ⟨e1, e2, e3⟩ : ((p, q) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)).1 = p ∧ ((p, q) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)).2 = q ∧ True := ⟨rfl, rfl, trivial⟩
  simp only [Prod.fst, Prod.snd] at *
  refine ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

lemma nsPar_spec (u1 u2 u3 : ℤ) (d1 d2 d3 : ℤ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : u1 * d1 + u2 * d2 + u3 * d3 = 0) (hne : ¬ (u1 = 0 ∧ u2 = 0 ∧ u3 = 0))
    (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < (nsPar u1 u2 u3 s t).1 ∧ 0 < (nsPar u1 u2 u3 s t).2.1 ∧ 0 < (nsPar u1 u2 u3 s t).2.2 ∧
    u1 * (nsPar u1 u2 u3 s t).1 + u2 * (nsPar u1 u2 u3 s t).2.1 + u3 * (nsPar u1 u2 u3 s t).2.2 = 0 ∧
    (nsPar u1 u2 u3 s t).1 + (nsPar u1 u2 u3 s t).2.1 + (nsPar u1 u2 u3 s t).2.2 ≤
      2 * (|u1| + |u2| + |u3|) * (s + t) := by
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have A1 := le_abs_self u1
  have A2 := le_abs_self u2
  have A3 := le_abs_self u3
  have B1 := neg_le_abs u1
  have B2 := neg_le_abs u2
  have B3 := neg_le_abs u3
  have N1 := abs_nonneg u1
  have N2 := abs_nonneg u2
  have N3 := abs_nonneg u3
  have S0 : (0 : ℤ) ≤ s := by positivity
  have T0 : (0 : ℤ) ≤ t := by positivity
  have P12 : 0 < d1 * d2 := mul_pos hd1 hd2
  have P13 : 0 < d1 * d3 := mul_pos hd1 hd3
  have P23 : 0 < d2 * d3 := mul_pos hd2 hd3
  have sg : ∀ x y : ℤ, 0 < y → 0 < x * y → 0 < x := by
    intro x y hy hxy
    by_contra h
    push Not at h
    nlinarith
  have sgn : ∀ x y : ℤ, 0 < y → x * y < 0 → x < 0 := by
    intro x y hy hxy
    by_contra h
    push Not at h
    nlinarith
  have K1 : u3 = 0 → 0 < u1 → u2 < 0 := by
    intro h3 h1
    apply sgn u2 d2 hd2
    rw [h3] at hu; nlinarith
  have K2 : u3 = 0 → u1 < 0 → 0 < u2 := by
    intro h3 h1
    apply sg u2 d2 hd2
    rw [h3] at hu; nlinarith
  have K3 : u3 = 0 → u1 ≤ 0 → u1 < 0 := by
    intro h3 h1
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have : u2 = 0 := by
        rw [h3, h] at hu
        have : u2 * d2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by omega)
      exact hne ⟨h, this, h3⟩
  have K4 : u2 = 0 → 0 < u1 → u3 < 0 := by
    intro h2 h1
    apply sgn u3 d3 hd3
    rw [h2] at hu; nlinarith
  have K5 : u2 = 0 → u1 < 0 → 0 < u3 := by
    intro h2 h1
    apply sg u3 d3 hd3
    rw [h2] at hu; nlinarith
  have K6 : u2 = 0 → u1 ≤ 0 → u1 < 0 := by
    intro h2 h1
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have : u3 = 0 := by
        rw [h2, h] at hu
        have : u3 * d3 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by omega)
      exact hne ⟨h, h2, this⟩
  have K7 : u1 = 0 → 0 < u2 → u3 < 0 := by
    intro h1 h2
    apply sgn u3 d3 hd3
    rw [h1] at hu; nlinarith
  have K8 : u1 = 0 → u2 < 0 → 0 < u3 := by
    intro h1 h2
    apply sg u3 d3 hd3
    rw [h1] at hu; nlinarith
  have K9 : u1 = 0 → u2 ≤ 0 → u2 < 0 := by
    intro h1 h2
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · exfalso
      have : u3 = 0 := by
        rw [h1, h] at hu
        have : u3 * d3 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by omega)
      exact hne ⟨h1, h, this⟩
  have K10 : 0 < u1 → 0 < u2 → u3 < 0 := by
    intro h1 h2
    apply sgn u3 d3 hd3
    nlinarith
  have K14 : u1 < 0 → u2 ≤ 0 → u2 ≠ 0 → u2 < 0 := fun _ h hne => lt_of_le_of_ne h hne
  have K15 : u1 < 0 → u2 < 0 → 0 < u3 := by
    intro h1 h2
    apply sg u3 d3 hd3
    nlinarith
  have S1 : (0 : ℤ) < s := by omega
  have T1 : (0 : ℤ) < t := by omega
  by_cases c1 : u3 = 0
  · by_cases c2 : 0 < u1
    · have k1 := K1 c1 c2
      have hval : nsPar u1 u2 u3 s t = ((-u2) * s, u1 * s, (t : ℤ)) := by
        unfold nsPar
        simp [c1, c2, neg_mul] <;> (try split) <;> simp_all [c1, c2, neg_mul]
      rw [hval]; dsimp only
      refine ⟨mul_pos (by linarith) S1, mul_pos c2 S1, by omega, ?_, ?_⟩
      · rw [c1]; ring
      ·
        have e := mul_le_mul_of_nonneg_right B2 (show (0:ℤ) ≤ s by positivity)
        have e := mul_le_mul_of_nonneg_right A1 (show (0:ℤ) ≤ s by positivity)
        ring_nf at *
        have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
          by_contra hA
          push Not at hA
          have z1 : |u1| = 0 := by omega
          have z2 : |u2| = 0 := by omega
          have z3 : |u3| = 0 := by omega
          exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
        have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
          have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
          linarith
        have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
          have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
          linarith
        have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
        ring_nf at hAt hAs hP3
        have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
        simp only [mul_two, two_mul, mul_add, add_mul] at *
        omega
    · have c2' : u1 ≤ 0 := le_of_not_gt c2
      have k3 := K3 c1 c2'
      have k2 := K2 c1 k3
      have hval : nsPar u1 u2 u3 s t = (u2 * s, (-u1) * s, (t : ℤ)) := by
        unfold nsPar
        simp [c1, c2, neg_mul] <;> (try split) <;> simp_all [c1, c2, neg_mul]
      rw [hval]; dsimp only
      refine ⟨mul_pos k2 S1, mul_pos (by linarith) S1, by omega, ?_, ?_⟩
      · rw [c1]; ring
      ·
        have e := mul_le_mul_of_nonneg_right A2 (show (0:ℤ) ≤ s by positivity)
        have e := mul_le_mul_of_nonneg_right B1 (show (0:ℤ) ≤ s by positivity)
        ring_nf at *
        have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
          by_contra hA
          push Not at hA
          have z1 : |u1| = 0 := by omega
          have z2 : |u2| = 0 := by omega
          have z3 : |u3| = 0 := by omega
          exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
        have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
          have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
          linarith
        have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
          have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
          linarith
        have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
        ring_nf at hAt hAs hP3
        have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
        simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
        simp only [mul_two, two_mul, mul_add, add_mul] at *
        omega
  · by_cases c3 : u2 = 0
    · by_cases c4 : 0 < u1
      · have k4 := K4 c3 c4
        have hval : nsPar u1 u2 u3 s t = ((-u3) * s, (t : ℤ), u1 * s) := by
          unfold nsPar
          simp [c1, c3, c4, neg_mul] <;> (try split) <;> simp_all [c1, c3, c4, neg_mul]
        rw [hval]; dsimp only
        refine ⟨mul_pos (by linarith) S1, by omega, mul_pos c4 S1, ?_, ?_⟩
        · rw [c3]; ring
        ·
          have e := mul_le_mul_of_nonneg_right B3 (show (0:ℤ) ≤ s by positivity)
          have e := mul_le_mul_of_nonneg_right A1 (show (0:ℤ) ≤ s by positivity)
          ring_nf at *
          have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
            by_contra hA
            push Not at hA
            have z1 : |u1| = 0 := by omega
            have z2 : |u2| = 0 := by omega
            have z3 : |u3| = 0 := by omega
            exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
          have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
            have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
            linarith
          have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
            have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
            linarith
          have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
          ring_nf at hAt hAs hP3
          have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
          simp only [mul_two, two_mul, mul_add, add_mul] at *
          omega
      · have c4' : u1 ≤ 0 := le_of_not_gt c4
        have k6 := K6 c3 c4'
        have k5 := K5 c3 k6
        have hval : nsPar u1 u2 u3 s t = (u3 * s, (t : ℤ), (-u1) * s) := by
          unfold nsPar
          simp [c1, c3, c4, neg_mul] <;> (try split) <;> simp_all [c1, c3, c4, neg_mul]
        rw [hval]; dsimp only
        refine ⟨mul_pos k5 S1, by omega, mul_pos (by linarith) S1, ?_, ?_⟩
        · rw [c3]; ring
        ·
          have e := mul_le_mul_of_nonneg_right A3 (show (0:ℤ) ≤ s by positivity)
          have e := mul_le_mul_of_nonneg_right B1 (show (0:ℤ) ≤ s by positivity)
          ring_nf at *
          have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
            by_contra hA
            push Not at hA
            have z1 : |u1| = 0 := by omega
            have z2 : |u2| = 0 := by omega
            have z3 : |u3| = 0 := by omega
            exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
          have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
            have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
            linarith
          have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
            have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
            linarith
          have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
          ring_nf at hAt hAs hP3
          have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
          simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
          simp only [mul_two, two_mul, mul_add, add_mul] at *
          omega
    · by_cases c5 : u1 = 0
      · by_cases c6 : 0 < u2
        · have k7 := K7 c5 c6
          have hval : nsPar u1 u2 u3 s t = ((t : ℤ), (-u3) * s, u2 * s) := by
            unfold nsPar
            simp [c1, c3, c5, c6, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c6, neg_mul]
          rw [hval]; dsimp only
          refine ⟨by omega, mul_pos (by linarith) S1, mul_pos c6 S1, ?_, ?_⟩
          · rw [c5]; ring
          ·
            have e := mul_le_mul_of_nonneg_right B3 (show (0:ℤ) ≤ s by positivity)
            have e := mul_le_mul_of_nonneg_right A2 (show (0:ℤ) ≤ s by positivity)
            ring_nf at *
            have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
              by_contra hA
              push Not at hA
              have z1 : |u1| = 0 := by omega
              have z2 : |u2| = 0 := by omega
              have z3 : |u3| = 0 := by omega
              exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
            have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
              have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
              linarith
            have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
              have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
              linarith
            have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
            ring_nf at hAt hAs hP3
            have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
            simp only [mul_two, two_mul, mul_add, add_mul] at *
            omega
        · have c6' : u2 ≤ 0 := le_of_not_gt c6
          have k9 := K9 c5 c6'
          have k8 := K8 c5 k9
          have hval : nsPar u1 u2 u3 s t = ((t : ℤ), u3 * s, (-u2) * s) := by
            unfold nsPar
            simp [c1, c3, c5, c6, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c6, neg_mul]
          rw [hval]; dsimp only
          refine ⟨by omega, mul_pos k8 S1, mul_pos (by linarith) S1, ?_, ?_⟩
          · rw [c5]; ring
          ·
            have e := mul_le_mul_of_nonneg_right A3 (show (0:ℤ) ≤ s by positivity)
            have e := mul_le_mul_of_nonneg_right B2 (show (0:ℤ) ≤ s by positivity)
            ring_nf at *
            have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
              by_contra hA
              push Not at hA
              have z1 : |u1| = 0 := by omega
              have z2 : |u2| = 0 := by omega
              have z3 : |u3| = 0 := by omega
              exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
            have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
              have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
              linarith
            have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
              have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
              linarith
            have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
            ring_nf at hAt hAs hP3
            have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
            simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
            simp only [mul_two, two_mul, mul_add, add_mul] at *
            omega
      · by_cases c7 : 0 < u1
        · by_cases c8 : 0 < u2
          · have k10 := K10 c7 c8
            have hval : nsPar u1 u2 u3 s t = ((-u3) * s, (-u3) * t, u1 * s + u2 * t) := by
              unfold nsPar
              simp [c1, c3, c5, c7, c8, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, neg_mul]
            rw [hval]; dsimp only
            refine ⟨mul_pos (by linarith) S1, mul_pos (by linarith) T1, by have p1 := mul_pos c7 S1; have p2 := mul_pos c8 T1; linarith, ?_, ?_⟩
            · ring
            ·
              have e := mul_le_mul_of_nonneg_right B3 (show (0:ℤ) ≤ s by positivity)
              have e := mul_le_mul_of_nonneg_right B3 (show (0:ℤ) ≤ t by positivity)
              have e := mul_le_mul_of_nonneg_right A1 (show (0:ℤ) ≤ s by positivity)
              have e := mul_le_mul_of_nonneg_right A2 (show (0:ℤ) ≤ t by positivity)
              ring_nf at *
              have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
                by_contra hA
                push Not at hA
                have z1 : |u1| = 0 := by omega
                have z2 : |u2| = 0 := by omega
                have z3 : |u3| = 0 := by omega
                exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
              have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
                have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
                linarith
              have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
                have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
                linarith
              have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
              ring_nf at hAt hAs hP3
              have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
              simp only [mul_two, two_mul, mul_add, add_mul] at *
              omega
          · have c8' : u2 < 0 := lt_of_le_of_ne (le_of_not_gt c8) c3
            by_cases c9 : 0 < u3
            · have hval : nsPar u1 u2 u3 s t = ((-u2) * s, u1 * s + u3 * t, (-u2) * t) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c8, c9, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, c9, neg_mul]
              rw [hval]; dsimp only
              refine ⟨mul_pos (by linarith) S1, by have p1 := mul_pos c7 S1; have p2 := mul_pos c9 T1; linarith, mul_pos (by linarith) T1, ?_, ?_⟩
              · ring
              ·
                have e := mul_le_mul_of_nonneg_right B2 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right B2 (show (0:ℤ) ≤ t by positivity)
                have e := mul_le_mul_of_nonneg_right A1 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right A3 (show (0:ℤ) ≤ t by positivity)
                ring_nf at *
                have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
                  by_contra hA
                  push Not at hA
                  have z1 : |u1| = 0 := by omega
                  have z2 : |u2| = 0 := by omega
                  have z3 : |u3| = 0 := by omega
                  exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
                have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
                  linarith
                have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
                  linarith
                have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
                ring_nf at hAt hAs hP3
                have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
                simp only [mul_two, two_mul, mul_add, add_mul] at *
                omega
            · have c9' : u3 < 0 := lt_of_le_of_ne (le_of_not_gt c9) c1
              have hval : nsPar u1 u2 u3 s t = ((-u2) * s + (-u3) * t, u1 * s, u1 * t) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c8, c9, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, c9, neg_mul]
              rw [hval]; dsimp only
              refine ⟨by have p1 := mul_pos (show (0:ℤ) < -u2 by linarith) S1; have p2 := mul_pos (show (0:ℤ) < -u3 by linarith) T1; linarith, mul_pos c7 S1, mul_pos c7 T1, ?_, ?_⟩
              · ring
              ·
                have e := mul_le_mul_of_nonneg_right B2 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right B3 (show (0:ℤ) ≤ t by positivity)
                have e := mul_le_mul_of_nonneg_right A1 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right A1 (show (0:ℤ) ≤ t by positivity)
                ring_nf at *
                have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
                  by_contra hA
                  push Not at hA
                  have z1 : |u1| = 0 := by omega
                  have z2 : |u2| = 0 := by omega
                  have z3 : |u3| = 0 := by omega
                  exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
                have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
                  linarith
                have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
                  linarith
                have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
                ring_nf at hAt hAs hP3
                have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
                simp only [mul_two, two_mul, mul_add, add_mul] at *
                omega
        · have c7' : u1 < 0 := lt_of_le_of_ne (le_of_not_gt c7) c5
          by_cases c10 : 0 < u2
          · by_cases c11 : 0 < u3
            · have hval : nsPar u1 u2 u3 s t = (u2 * s + u3 * t, (-u1) * s, (-u1) * t) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c10, c11, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, c11, neg_mul]
              rw [hval]; dsimp only
              refine ⟨by have p1 := mul_pos c10 S1; have p2 := mul_pos c11 T1; linarith, mul_pos (by linarith) S1, mul_pos (by linarith) T1, ?_, ?_⟩
              · ring
              ·
                have e := mul_le_mul_of_nonneg_right A2 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right A3 (show (0:ℤ) ≤ t by positivity)
                have e := mul_le_mul_of_nonneg_right B1 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right B1 (show (0:ℤ) ≤ t by positivity)
                ring_nf at *
                have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
                  by_contra hA
                  push Not at hA
                  have z1 : |u1| = 0 := by omega
                  have z2 : |u2| = 0 := by omega
                  have z3 : |u3| = 0 := by omega
                  exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
                have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
                  linarith
                have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
                  linarith
                have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
                ring_nf at hAt hAs hP3
                have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
                simp only [mul_two, two_mul, mul_add, add_mul] at *
                omega
            · have hval : nsPar u1 u2 u3 s t = (u2 * s, (-u1) * s + (-u3) * t, u2 * t) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c10, c11, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, c11, neg_mul]
              rw [hval]; dsimp only
              refine ⟨mul_pos c10 S1, by have p1 := mul_pos (show (0:ℤ) < -u1 by linarith) S1; have p2 : 0 ≤ (-u3) * (t:ℤ) := mul_nonneg (by linarith [c11]) (by positivity); linarith, mul_pos c10 T1, ?_, ?_⟩
              · ring
              ·
                have e := mul_le_mul_of_nonneg_right A2 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right A2 (show (0:ℤ) ≤ t by positivity)
                have e := mul_le_mul_of_nonneg_right B1 (show (0:ℤ) ≤ s by positivity)
                have e := mul_le_mul_of_nonneg_right B3 (show (0:ℤ) ≤ t by positivity)
                ring_nf at *
                have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
                  by_contra hA
                  push Not at hA
                  have z1 : |u1| = 0 := by omega
                  have z2 : |u2| = 0 := by omega
                  have z3 : |u3| = 0 := by omega
                  exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
                have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
                  linarith
                have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
                  have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
                  linarith
                have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
                ring_nf at hAt hAs hP3
                have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
                simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
                simp only [mul_two, two_mul, mul_add, add_mul] at *
                omega
          · have c10' : u2 < 0 := lt_of_le_of_ne (le_of_not_gt c10) c3
            have k15 := K15 c7' c10'
            have hval : nsPar u1 u2 u3 s t = (u3 * s, u3 * t, (-u1) * s + (-u2) * t) := by
              unfold nsPar
              simp [c1, c3, c5, c7, c10, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, neg_mul]
            rw [hval]; dsimp only
            refine ⟨mul_pos k15 S1, mul_pos k15 T1, by have p1 := mul_pos (show (0:ℤ) < -u1 by linarith) S1; have p2 := mul_pos (show (0:ℤ) < -u2 by linarith) T1; linarith, ?_, ?_⟩
            · ring
            ·
              have e := mul_le_mul_of_nonneg_right A3 (show (0:ℤ) ≤ s by positivity)
              have e := mul_le_mul_of_nonneg_right A3 (show (0:ℤ) ≤ t by positivity)
              have e := mul_le_mul_of_nonneg_right B1 (show (0:ℤ) ≤ s by positivity)
              have e := mul_le_mul_of_nonneg_right B2 (show (0:ℤ) ≤ t by positivity)
              ring_nf at *
              have hA1 : 1 ≤ |u1| + |u2| + |u3| := by
                by_contra hA
                push Not at hA
                have z1 : |u1| = 0 := by omega
                have z2 : |u2| = 0 := by omega
                have z3 : |u3| = 0 := by omega
                exact hne ⟨abs_eq_zero.1 z1, abs_eq_zero.1 z2, abs_eq_zero.1 z3⟩
              have hAt : ((t:ℤ)) ≤ (|u1| + |u2| + |u3|) * t := by
                have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ t by positivity)
                linarith
              have hAs : ((s:ℤ)) ≤ (|u1| + |u2| + |u3|) * s := by
                have := mul_le_mul_of_nonneg_right hA1 (show (0:ℤ) ≤ s by positivity)
                linarith
              have hP3 : 0 ≤ (|u1| + |u2| + |u3|) * ((s:ℤ) + t) := mul_nonneg (by omega) (by omega)
              ring_nf at hAt hAs hP3
              have nn_u1_s : 0 ≤ |u1| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u1_t : 0 ≤ |u1| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u2_s : 0 ≤ |u2| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u2_t : 0 ≤ |u2| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u3_s : 0 ≤ |u3| * (s:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              have nn_u3_t : 0 ≤ |u3| * (t:ℤ) := mul_nonneg (abs_nonneg _) (by positivity)
              simp only [mul_comm (↑s : ℤ), mul_comm (↑t : ℤ), mul_assoc, mul_left_comm] at *
              simp only [mul_two, two_mul, mul_add, add_mul] at *
              omega

/-- Coprime positive pairs in a common ratio are equal. -/
lemma ns_coprime_ratio (s1 t1 s2 t2 : ℕ) (h1 : Nat.Coprime s1 t1) (h2 : Nat.Coprime s2 t2)
    (hs2 : 0 < s2) (ht2 : 0 < t2) (he : s1 * t2 = s2 * t1) : s1 = s2 ∧ t1 = t2 := by
  have hd1 : s1 ∣ s2 := by
    apply Nat.Coprime.dvd_of_dvd_mul_right h1
    exact ⟨t2, by linear_combination -he⟩
  have hd2 : s2 ∣ s1 := by
    apply Nat.Coprime.dvd_of_dvd_mul_right h2
    exact ⟨t1, by linear_combination he⟩
  have hs : s1 = s2 := Nat.dvd_antisymm hd1 hd2
  have hs1 : 0 < s1 := by rw [hs]; exact hs2
  subst hs
  refine ⟨rfl, ?_⟩
  have := he
  exact (Nat.eq_of_mul_eq_mul_left hs1 this).symm

lemma ns_S_lower (h : ℕ) (hh : 0 < h) : (2 * h + 1) ^ 3 < (nsS (12 * h ^ 2)).card := by
  set M := 12 * h ^ 2 with hM
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hS := ns_S_card M hM1
  have hMq : (M : ℚ) = 12 * (h : ℚ) ^ 2 := by rw [hM]; push_cast; ring
  have hh1 : (1 : ℚ) ≤ h := by exact_mod_cast hh
  have hcube : (((2 * h + 1) ^ 3 : ℕ) : ℚ) < ((M * M : ℕ) : ℚ) / 4 := by
    push_cast
    rw [hMq]
    rcases Nat.lt_or_ge h 2 with h2 | h2
    · have : h = 1 := by omega
      subst this; norm_num
    · have h2' : (2 : ℚ) ≤ h := by exact_mod_cast h2
      nlinarith [sq_nonneg ((h : ℚ) - 2), sq_nonneg (h : ℚ), mul_le_mul h2' h2' (by norm_num) (by positivity)]
  have hSq : ((M * M : ℕ) : ℚ) ≤ 4 * ((nsS M).card : ℚ) := by exact_mod_cast hS
  have : (((2 * h + 1) ^ 3 : ℕ) : ℚ) < ((nsS M).card : ℚ) := by linarith
  exact_mod_cast this

lemma nsPar_linear (u1 u2 u3 : ℤ) (s t : ℕ) :
    nsPar u1 u2 u3 s t =
      ((s : ℤ) * (nsPar u1 u2 u3 1 0).1 + (t : ℤ) * (nsPar u1 u2 u3 0 1).1,
       (s : ℤ) * (nsPar u1 u2 u3 1 0).2.1 + (t : ℤ) * (nsPar u1 u2 u3 0 1).2.1,
       (s : ℤ) * (nsPar u1 u2 u3 1 0).2.2 + (t : ℤ) * (nsPar u1 u2 u3 0 1).2.2) := by
  unfold nsPar
  split_ifs <;> simp <;> ring_nf <;> simp

/-- The normalized triple built from gaps. -/
def nsTriple (u1 u2 u3 : ℤ) (s t : ℕ) : ℤ × ℤ × ℤ :=
  ((nsPar u1 u2 u3 s t).1, (nsPar u1 u2 u3 s t).1 + (nsPar u1 u2 u3 s t).2.1,
    (nsPar u1 u2 u3 s t).1 + (nsPar u1 u2 u3 s t).2.1 + (nsPar u1 u2 u3 s t).2.2)

lemma ns_dot_gaps (y : ℤ × ℤ × ℤ) (g1 g2 g3 : ℤ) :
    nsDot y g1 (g1 + g2) (g1 + g2 + g3) = (y.1 + y.2.1 + y.2.2) * g1 + (y.2.1 + y.2.2) * g2 + y.2.2 * g3 := by
  simp only [nsDot]; ring

lemma nsTriple_linear (u1 u2 u3 : ℤ) (s t : ℕ) (y : ℤ × ℤ × ℤ) :
    nsDot y (nsTriple u1 u2 u3 s t).1 (nsTriple u1 u2 u3 s t).2.1 (nsTriple u1 u2 u3 s t).2.2 =
      (s : ℤ) * nsDot y (nsTriple u1 u2 u3 1 0).1 (nsTriple u1 u2 u3 1 0).2.1 (nsTriple u1 u2 u3 1 0).2.2 +
      (t : ℤ) * nsDot y (nsTriple u1 u2 u3 0 1).1 (nsTriple u1 u2 u3 0 1).2.1 (nsTriple u1 u2 u3 0 1).2.2 := by
  have hl := nsPar_linear u1 u2 u3 s t
  simp only [nsTriple, nsDot]
  rw [hl]
  dsimp only
  ring

lemma ns_cross_zero_right (x y : ℤ × ℤ × ℤ) (hy : y ≠ (0, 0, 0)) (hc : nsCross x y = (0, 0, 0))
    (w : ℤ × ℤ × ℤ) (hw : nsDot y w.1 w.2.1 w.2.2 = 0) : nsDot x w.1 w.2.1 w.2.2 = 0 := by
  apply ns_cross_zero_dot y x hy ?_ w hw
  simp only [nsCross, Prod.mk.injEq] at hc ⊢
  obtain ⟨c1, c2, c3⟩ := hc
  exact ⟨by linarith, by linarith, by linarith⟩

lemma ns_par_indep (u1 u2 u3 : ℤ) (d1 d2 d3 : ℤ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : u1 * d1 + u2 * d2 + u3 * d3 = 0) (hne : ¬ (u1 = 0 ∧ u2 = 0 ∧ u3 = 0)) :
    nsCross (nsTriple u1 u2 u3 1 0) (nsTriple u1 u2 u3 0 1) ≠ (0, 0, 0) := by
  have sg : ∀ x y : ℤ, 0 < y → 0 < x * y → 0 < x := by
    intro x y hy hxy
    by_contra h
    push Not at h
    nlinarith
  have sgn : ∀ x y : ℤ, 0 < y → x * y < 0 → x < 0 := by
    intro x y hy hxy
    by_contra h
    push Not at h
    nlinarith
  have K1 : u3 = 0 → 0 < u1 → u2 < 0 := by
    intro h3 h1
    apply sgn u2 d2 hd2
    rw [h3] at hu; nlinarith
  have K2 : u3 = 0 → u1 < 0 → 0 < u2 := by
    intro h3 h1
    apply sg u2 d2 hd2
    rw [h3] at hu; nlinarith
  have K3 : u3 = 0 → u1 ≤ 0 → u1 < 0 := by
    intro h3 h1
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have : u2 = 0 := by
        rw [h3, h] at hu
        have : u2 * d2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by omega)
      exact hne ⟨h, this, h3⟩
  have K4 : u2 = 0 → 0 < u1 → u3 < 0 := by
    intro h2 h1
    apply sgn u3 d3 hd3
    rw [h2] at hu; nlinarith
  have K5 : u2 = 0 → u1 < 0 → 0 < u3 := by
    intro h2 h1
    apply sg u3 d3 hd3
    rw [h2] at hu; nlinarith
  have K6 : u2 = 0 → u1 ≤ 0 → u1 < 0 := by
    intro h2 h1
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have : u3 = 0 := by
        rw [h2, h] at hu
        have : u3 * d3 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by omega)
      exact hne ⟨h, h2, this⟩
  have K7 : u1 = 0 → 0 < u2 → u3 < 0 := by
    intro h1 h2
    apply sgn u3 d3 hd3
    rw [h1] at hu; nlinarith
  have K8 : u1 = 0 → u2 < 0 → 0 < u3 := by
    intro h1 h2
    apply sg u3 d3 hd3
    rw [h1] at hu; nlinarith
  have K9 : u1 = 0 → u2 ≤ 0 → u2 < 0 := by
    intro h1 h2
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · exfalso
      have : u3 = 0 := by
        rw [h1, h] at hu
        have : u3 * d3 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by omega)
      exact hne ⟨h1, h, this⟩
  have K10 : 0 < u1 → 0 < u2 → u3 < 0 := by
    intro h1 h2
    apply sgn u3 d3 hd3
    nlinarith
  have K14 : u1 < 0 → u2 ≤ 0 → u2 ≠ 0 → u2 < 0 := fun _ h hne => lt_of_le_of_ne h hne
  have K15 : u1 < 0 → u2 < 0 → 0 < u3 := by
    intro h1 h2
    apply sg u3 d3 hd3
    nlinarith
  intro hc
  by_cases c1 : u3 = 0
  ·
    by_cases c2 : 0 < u1
    · have hv10 : nsPar u1 u2 u3 1 0 = ((-u2) * 1, u1 * 1, 0) := by
        unfold nsPar
        simp [c1, c2, neg_mul] <;> (try split) <;> simp_all [c1, c2, neg_mul]
      have hv01 : nsPar u1 u2 u3 0 1 = ((-u2) * 0, u1 * 0, 1) := by
        unfold nsPar
        simp [c1, c2, neg_mul] <;> (try split) <;> simp_all [c1, c2, neg_mul]
      simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
      push_cast at hc
      obtain ⟨hc1, hc2, hc3⟩ := hc
      have hc' : u2 = 0 := by linear_combination hc2
      have k := K1 c1 c2; omega
    · have hv10 : nsPar u1 u2 u3 1 0 = (u2 * 1, (-u1) * 1, 0) := by
        unfold nsPar
        simp [c1, c2, neg_mul] <;> (try split) <;> simp_all [c1, c2, neg_mul]
      have hv01 : nsPar u1 u2 u3 0 1 = (u2 * 0, (-u1) * 0, 1) := by
        unfold nsPar
        simp [c1, c2, neg_mul] <;> (try split) <;> simp_all [c1, c2, neg_mul]
      simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
      push_cast at hc
      obtain ⟨hc1, hc2, hc3⟩ := hc
      have hc' : -u2 = 0 := by linear_combination hc2
      have k3 := K3 c1 (le_of_not_gt c2); have k := K2 c1 k3; omega
  ·
    by_cases c3 : u2 = 0
    ·
      by_cases c4 : 0 < u1
      · have hv10 : nsPar u1 u2 u3 1 0 = ((-u3) * 1, 0, u1 * 1) := by
          unfold nsPar
          simp [c1, c3, c4, neg_mul] <;> (try split) <;> simp_all [c1, c3, c4, neg_mul]
        have hv01 : nsPar u1 u2 u3 0 1 = ((-u3) * 0, 1, u1 * 0) := by
          unfold nsPar
          simp [c1, c3, c4, neg_mul] <;> (try split) <;> simp_all [c1, c3, c4, neg_mul]
        simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
        push_cast at hc
        obtain ⟨hc1, hc2, hc3⟩ := hc
        have hc' : -u1 = 0 := by linear_combination hc1 + hc2 + hc3
        omega
      · have hv10 : nsPar u1 u2 u3 1 0 = (u3 * 1, 0, (-u1) * 1) := by
          unfold nsPar
          simp [c1, c3, c4, neg_mul] <;> (try split) <;> simp_all [c1, c3, c4, neg_mul]
        have hv01 : nsPar u1 u2 u3 0 1 = (u3 * 0, 1, (-u1) * 0) := by
          unfold nsPar
          simp [c1, c3, c4, neg_mul] <;> (try split) <;> simp_all [c1, c3, c4, neg_mul]
        simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
        push_cast at hc
        obtain ⟨hc1, hc2, hc3⟩ := hc
        have hc' : u1 = 0 := by linear_combination hc1 + hc2 + hc3
        have k6 := K6 c3 (le_of_not_gt c4); omega
    ·
      by_cases c5 : u1 = 0
      ·
        by_cases c6 : 0 < u2
        · have hv10 : nsPar u1 u2 u3 1 0 = (0, (-u3) * 1, u2 * 1) := by
            unfold nsPar
            simp [c1, c3, c5, c6, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c6, neg_mul]
          have hv01 : nsPar u1 u2 u3 0 1 = (1, (-u3) * 0, u2 * 0) := by
            unfold nsPar
            simp [c1, c3, c5, c6, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c6, neg_mul]
          simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
          push_cast at hc
          obtain ⟨hc1, hc2, hc3⟩ := hc
          have hc' : -u2 = 0 := by linear_combination hc1
          have k := K7 c5 c6; omega
        · have hv10 : nsPar u1 u2 u3 1 0 = (0, u3 * 1, (-u2) * 1) := by
            unfold nsPar
            simp [c1, c3, c5, c6, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c6, neg_mul]
          have hv01 : nsPar u1 u2 u3 0 1 = (1, u3 * 0, (-u2) * 0) := by
            unfold nsPar
            simp [c1, c3, c5, c6, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c6, neg_mul]
          simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
          push_cast at hc
          obtain ⟨hc1, hc2, hc3⟩ := hc
          have hc' : u2 = 0 := by linear_combination hc1
          have k9 := K9 c5 (le_of_not_gt c6); have k := K8 c5 k9; omega
      ·
        by_cases c7 : 0 < u1
        ·
          by_cases c8 : 0 < u2
          · have hv10 : nsPar u1 u2 u3 1 0 = ((-u3) * 1, (-u3) * 0, u1 * 1 + u2 * 0) := by
              unfold nsPar
              simp [c1, c3, c5, c7, c8, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, neg_mul]
            have hv01 : nsPar u1 u2 u3 0 1 = ((-u3) * 0, (-u3) * 1, u1 * 0 + u2 * 1) := by
              unfold nsPar
              simp [c1, c3, c5, c7, c8, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, neg_mul]
            simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
            push_cast at hc
            obtain ⟨hc1, hc2, hc3⟩ := hc
            have hc' : u3 * u3 = 0 := by linear_combination hc3
            have k := K10 c7 c8; have hp : u3 * u3 > 0 := mul_pos_of_neg_of_neg k k; omega
          ·
            by_cases c9 : 0 < u3
            · have hv10 : nsPar u1 u2 u3 1 0 = ((-u2) * 1, u1 * 1 + u3 * 0, (-u2) * 0) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c8, c9, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, c9, neg_mul]
              have hv01 : nsPar u1 u2 u3 0 1 = ((-u2) * 0, u1 * 0 + u3 * 1, (-u2) * 1) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c8, c9, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, c9, neg_mul]
              simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
              push_cast at hc
              obtain ⟨hc1, hc2, hc3⟩ := hc
              have hc' : -(u2 * u3) = 0 := by linear_combination hc3
              have h2 : u2 < 0 := lt_of_le_of_ne (le_of_not_gt c8) c3; have hp : u2 * u3 < 0 := mul_neg_of_neg_of_pos h2 c9; omega
            · have hv10 : nsPar u1 u2 u3 1 0 = ((-u2) * 1 + (-u3) * 0, u1 * 1, u1 * 0) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c8, c9, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, c9, neg_mul]
              have hv01 : nsPar u1 u2 u3 0 1 = ((-u2) * 0 + (-u3) * 1, u1 * 0, u1 * 1) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c8, c9, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c8, c9, neg_mul]
              simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
              push_cast at hc
              obtain ⟨hc1, hc2, hc3⟩ := hc
              have hc' : u1 * u3 = 0 := by linear_combination hc3
              have h3 : u3 < 0 := lt_of_le_of_ne (le_of_not_gt c9) c1; have hp : u1 * u3 < 0 := mul_neg_of_pos_of_neg c7 h3; omega
        ·
          by_cases c10 : 0 < u2
          ·
            by_cases c11 : 0 < u3
            · have hv10 : nsPar u1 u2 u3 1 0 = (u2 * 1 + u3 * 0, (-u1) * 1, (-u1) * 0) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c10, c11, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, c11, neg_mul]
              have hv01 : nsPar u1 u2 u3 0 1 = (u2 * 0 + u3 * 1, (-u1) * 0, (-u1) * 1) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c10, c11, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, c11, neg_mul]
              simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
              push_cast at hc
              obtain ⟨hc1, hc2, hc3⟩ := hc
              have hc' : u1 * u3 = 0 := by linear_combination hc3
              have h1 : u1 < 0 := lt_of_le_of_ne (le_of_not_gt c7) c5; have hp : u1 * u3 < 0 := mul_neg_of_neg_of_pos h1 c11; omega
            · have hv10 : nsPar u1 u2 u3 1 0 = (u2 * 1, (-u1) * 1 + (-u3) * 0, u2 * 0) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c10, c11, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, c11, neg_mul]
              have hv01 : nsPar u1 u2 u3 0 1 = (u2 * 0, (-u1) * 0 + (-u3) * 1, u2 * 1) := by
                unfold nsPar
                simp [c1, c3, c5, c7, c10, c11, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, c11, neg_mul]
              simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
              push_cast at hc
              obtain ⟨hc1, hc2, hc3⟩ := hc
              have hc' : -(u2 * u3) = 0 := by linear_combination hc3
              have h3 : u3 < 0 := lt_of_le_of_ne (le_of_not_gt c11) c1; have hp : u2 * u3 < 0 := mul_neg_of_pos_of_neg c10 h3; omega
          · have hv10 : nsPar u1 u2 u3 1 0 = (u3 * 1, u3 * 0, (-u1) * 1 + (-u2) * 0) := by
              unfold nsPar
              simp [c1, c3, c5, c7, c10, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, neg_mul]
            have hv01 : nsPar u1 u2 u3 0 1 = (u3 * 0, u3 * 1, (-u1) * 0 + (-u2) * 1) := by
              unfold nsPar
              simp [c1, c3, c5, c7, c10, neg_mul] <;> (try split) <;> simp_all [c1, c3, c5, c7, c10, neg_mul]
            simp only [nsTriple, hv10, hv01, nsCross, Prod.mk.injEq, ne_eq, not_and_or] at hc
            push_cast at hc
            obtain ⟨hc1, hc2, hc3⟩ := hc
            have hc' : u3 * u3 = 0 := by linear_combination hc3
            have h1 : u1 < 0 := lt_of_le_of_ne (le_of_not_gt c7) c5; have h2 : u2 < 0 := lt_of_le_of_ne (le_of_not_gt c10) c3; have k := K15 h1 h2; have hp : u3 * u3 > 0 := mul_pos k k; omega

lemma ns_cross_cross (V W x : ℤ × ℤ × ℤ) (hV : nsDot V x.1 x.2.1 x.2.2 = 0)
    (hW : nsDot W x.1 x.2.1 x.2.2 = 0) : nsCross x (nsCross V W) = (0, 0, 0) := by
  simp only [nsDot] at hV hW
  simp only [nsCross, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-W.1) * hV + V.1 * hW
  · linear_combination (-W.2.1) * hV + V.2.1 * hW
  · linear_combination (-W.2.2) * hV + V.2.2 * hW

/-- Two vectors parallel to a common nonzero vector are parallel to each other. -/
lemma ns_parallel_trans (v x y : ℤ × ℤ × ℤ) (hv : v ≠ (0, 0, 0))
    (hx : nsCross x v = (0, 0, 0)) (hy : nsCross y v = (0, 0, 0)) : nsCross x y = (0, 0, 0) := by
  simp only [nsCross, Prod.mk.injEq] at hx hy ⊢
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  by_cases hv1 : v.1 = 0
  · by_cases hv2 : v.2.1 = 0
    · have hv3 : v.2.2 ≠ 0 := by
        intro h; exact hv (Prod.ext hv1 (Prod.ext hv2 h))
      have hx1 : x.1 = 0 := by
        have hxx : x.1 * v.2.2 = 0 := by rw [hv1] at a2; linarith
        exact (mul_eq_zero.1 hxx).resolve_right hv3
      have hy1 : y.1 = 0 := by
        have hxx : y.1 * v.2.2 = 0 := by rw [hv1] at b2; linarith
        exact (mul_eq_zero.1 hxx).resolve_right hv3
      have hx2 : x.2.1 = 0 := by
        have hxx : x.2.1 * v.2.2 = 0 := by rw [hv2] at a1; linarith
        exact (mul_eq_zero.1 hxx).resolve_right hv3
      have hy2 : y.2.1 = 0 := by
        have hxx : y.2.1 * v.2.2 = 0 := by rw [hv2] at b1; linarith
        exact (mul_eq_zero.1 hxx).resolve_right hv3
      rw [hx1, hy1, hx2, hy2]; simp
    · have hx1 : x.1 = 0 := by
        have hxx : x.1 * v.2.1 = 0 := by rw [hv1] at a3; linarith
        exact (mul_eq_zero.1 hxx).resolve_right hv2
      have hy1 : y.1 = 0 := by
        have hxx : y.1 * v.2.1 = 0 := by rw [hv1] at b3; linarith
        exact (mul_eq_zero.1 hxx).resolve_right hv2
      rw [hx1, hy1]
      simp only [zero_mul, sub_zero, mul_zero, and_true]
      have hxv : x.2.1 * v.2.2 = x.2.2 * v.2.1 := by linarith
      have hyv : y.2.1 * v.2.2 = y.2.2 * v.2.1 := by linarith
      have hfin : v.2.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) = 0 := by
        linear_combination y.2.1 * hxv - x.2.1 * hyv
      exact (mul_eq_zero.1 hfin).resolve_left hv2
  · have hxy3 : x.1 * y.2.1 - x.2.1 * y.1 = 0 := by
      have hxv : x.1 * v.2.1 = x.2.1 * v.1 := by linarith
      have hyv : y.1 * v.2.1 = y.2.1 * v.1 := by linarith
      have hfin : v.1 * (x.1 * y.2.1 - x.2.1 * y.1) = 0 := by
        linear_combination y.1 * hxv - x.1 * hyv
      exact (mul_eq_zero.1 hfin).resolve_left hv1
    have hxy2 : x.2.2 * y.1 - x.1 * y.2.2 = 0 := by
      have hxv : x.2.2 * v.1 = x.1 * v.2.2 := by linarith
      have hyv : y.2.2 * v.1 = y.1 * v.2.2 := by linarith
      have hfin : v.1 * (x.2.2 * y.1 - x.1 * y.2.2) = 0 := by
        linear_combination y.1 * hxv - x.1 * hyv
      exact (mul_eq_zero.1 hfin).resolve_left hv1
    have hxy1 : x.2.1 * y.2.2 - x.2.2 * y.2.1 = 0 := by
      have hxv : x.1 * v.2.1 = x.2.1 * v.1 := by linarith
      have hyv : y.1 * v.2.2 = y.2.2 * v.1 := by linarith
      have hxv2 : x.1 * v.2.2 = x.2.2 * v.1 := by linarith
      have hyv2 : y.1 * v.2.1 = y.2.1 * v.1 := by linarith
      have hfin : v.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) = 0 := by
        linear_combination (-y.2.1) * a2 - y.2.2 * a3 - x.1 * b1
      exact (mul_eq_zero.1 hfin).resolve_left hv1
    exact ⟨hxy1, hxy2, hxy3⟩

lemma ns_par_dot_zero (u1 u2 u3 : ℤ) (d1 d2 d3 : ℤ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : u1 * d1 + u2 * d2 + u3 * d3 = 0) (hne : ¬ (u1 = 0 ∧ u2 = 0 ∧ u3 = 0)) (s t : ℕ) :
    u1 * (nsPar u1 u2 u3 s t).1 + u2 * (nsPar u1 u2 u3 s t).2.1 + u3 * (nsPar u1 u2 u3 s t).2.2 = 0 := by
  have h11 := (nsPar_spec u1 u2 u3 d1 d2 d3 hd1 hd2 hd3 hu hne 1 1 (by omega) (by omega)).2.2.2.1
  have h21 := (nsPar_spec u1 u2 u3 d1 d2 d3 hd1 hd2 hd3 hu hne 2 1 (by omega) (by omega)).2.2.2.1
  have h12 := (nsPar_spec u1 u2 u3 d1 d2 d3 hd1 hd2 hd3 hu hne 1 2 (by omega) (by omega)).2.2.2.1
  have lin := fun s t => nsPar_linear u1 u2 u3 s t
  -- u·par(s,t) = s * u·par(1,0) + t * u·par(0,1)
  have expand : ∀ s t : ℕ,
      u1 * (nsPar u1 u2 u3 s t).1 + u2 * (nsPar u1 u2 u3 s t).2.1 + u3 * (nsPar u1 u2 u3 s t).2.2 =
      (s : ℤ) * (u1 * (nsPar u1 u2 u3 1 0).1 + u2 * (nsPar u1 u2 u3 1 0).2.1 + u3 * (nsPar u1 u2 u3 1 0).2.2) +
      (t : ℤ) * (u1 * (nsPar u1 u2 u3 0 1).1 + u2 * (nsPar u1 u2 u3 0 1).2.1 + u3 * (nsPar u1 u2 u3 0 1).2.2) := by
    intro s t
    rw [lin s t]
    dsimp only
    ring
  rw [expand 1 1] at h11
  rw [expand 2 1] at h21
  rw [expand 1 2] at h12
  have e10 : u1 * (nsPar u1 u2 u3 1 0).1 + u2 * (nsPar u1 u2 u3 1 0).2.1 + u3 * (nsPar u1 u2 u3 1 0).2.2 = 0 := by
    push_cast at h11 h21; linarith
  have e01 : u1 * (nsPar u1 u2 u3 0 1).1 + u2 * (nsPar u1 u2 u3 0 1).2.1 + u3 * (nsPar u1 u2 u3 0 1).2.2 = 0 := by
    push_cast at h11 h12; linarith
  rw [expand s t, e10, e01]; ring

lemma ns_span (x : ℤ × ℤ × ℤ) (hx : x ≠ (0, 0, 0)) (u1 u2 u3 : ℤ)
    (hu1 : u1 = x.1 + x.2.1 + x.2.2) (hu2 : u2 = x.2.1 + x.2.2) (hu3 : u3 = x.2.2)
    (d1 d2 d3 : ℤ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hu : u1 * d1 + u2 * d2 + u3 * d3 = 0)
    (y : ℤ × ℤ × ℤ)
    (hy1 : nsDot y (nsTriple u1 u2 u3 1 0).1 (nsTriple u1 u2 u3 1 0).2.1 (nsTriple u1 u2 u3 1 0).2.2 = 0)
    (hy2 : nsDot y (nsTriple u1 u2 u3 0 1).1 (nsTriple u1 u2 u3 0 1).2.1 (nsTriple u1 u2 u3 0 1).2.2 = 0) :
    nsCross x y = (0, 0, 0) := by
  have hne : ¬ (u1 = 0 ∧ u2 = 0 ∧ u3 = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hx
    have hx3 : x.2.2 = 0 := by omega
    have hx2 : x.2.1 = 0 := by omega
    have hx1 : x.1 = 0 := by omega
    exact Prod.ext hx1 (Prod.ext hx2 hx3)
  have orth : ∀ s t : ℕ,
      nsDot x (nsTriple u1 u2 u3 s t).1 (nsTriple u1 u2 u3 s t).2.1 (nsTriple u1 u2 u3 s t).2.2 = 0 := by
    intro s t
    simp only [nsTriple]
    rw [ns_dot_gaps, ← hu1, ← hu2, ← hu3]
    exact ns_par_dot_zero u1 u2 u3 d1 d2 d3 hd1 hd2 hd3 hu hne s t
  set V := nsTriple u1 u2 u3 1 0 with hV
  set W := nsTriple u1 u2 u3 0 1 with hW
  have hVx : nsDot V x.1 x.2.1 x.2.2 = 0 := by
    have := orth 1 0; simp only [nsDot] at this ⊢; linarith
  have hWx : nsDot W x.1 x.2.1 x.2.2 = 0 := by
    have := orth 0 1; simp only [nsDot] at this ⊢; linarith
  have hVy : nsDot V y.1 y.2.1 y.2.2 = 0 := by
    simp only [nsDot] at hy1 ⊢; linarith
  have hWy : nsDot W y.1 y.2.1 y.2.2 = 0 := by
    simp only [nsDot] at hy2 ⊢; linarith
  have hVW : nsCross V W ≠ (0, 0, 0) := ns_par_indep u1 u2 u3 d1 d2 d3 hd1 hd2 hd3 hu hne
  have cx := ns_cross_cross V W x hVx hWx
  have cy := ns_cross_cross V W y hVy hWy
  exact ns_parallel_trans (nsCross V W) x y hVW cx cy

lemma ns_dot_symm (y : ℤ × ℤ × ℤ) (a b c : ℤ) :
    nsDot y a b c = y.1 * a + y.2.1 * b + y.2.2 * c := rfl

/-- At most one coprime pair in S kills a nonzero linear form. -/
lemma ns_form_unique (α β : ℤ) (hαβ : ¬ (α = 0 ∧ β = 0)) (s1 t1 s2 t2 : ℕ)
    (hs1 : 1 ≤ s1) (ht1 : 1 ≤ t1) (hs2 : 1 ≤ s2) (ht2 : 1 ≤ t2)
    (hc1 : Nat.Coprime s1 t1) (hc2 : Nat.Coprime s2 t2)
    (e1 : α * s1 + β * t1 = 0) (e2 : α * s2 + β * t2 = 0) : s1 = s2 ∧ t1 = t2 := by
  have hs1' : (0 : ℤ) < s1 := by exact_mod_cast hs1
  have ht1' : (0 : ℤ) < t1 := by exact_mod_cast ht1
  have hs2' : (0 : ℤ) < s2 := by exact_mod_cast hs2
  have ht2' : (0 : ℤ) < t2 := by exact_mod_cast ht2
  have hα : α ≠ 0 := by
    intro h
    rw [h] at e1
    have : β * t1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact hαβ ⟨h, h'⟩
    · omega
  have hβ : β ≠ 0 := by
    intro h
    rw [h] at e1
    have : α * s1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact hα h'
    · omega
  have hratio : (s1 : ℤ) * t2 = (s2 : ℤ) * t1 := by
    have k1 : α * ((s1 : ℤ) * t2) = - β * ((t1 : ℤ) * t2) := by linear_combination (t2 : ℤ) * e1
    have k2 : α * ((s2 : ℤ) * t1) = - β * ((t2 : ℤ) * t1) := by linear_combination (t1 : ℤ) * e2
    have : α * ((s1 : ℤ) * t2 - (s2 : ℤ) * t1) = 0 := by linear_combination k1 - k2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hα
    · linarith
  have hnat : s1 * t2 = s2 * t1 := by exact_mod_cast hratio
  exact ns_coprime_ratio s1 t1 s2 t2 hc1 hc2 (by omega) (by omega) hnat


/-- Rank-one case: the relation space is spanned by one nonzero vector. -/
lemma ns_case1 (h : ℕ) (hh : 0 < h) (a b c : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (x : ℤ × ℤ × ℤ) (hx : x ∈ nsD h) (hx0 : x ≠ (0, 0, 0)) (hxr : nsDot x a b c = 0)
    (hrank : ∀ y ∈ nsD h, nsDot y a b c = 0 → nsCross x y = (0, 0, 0)) :
    (nsmulRec h ({0, a, b, c} : Finset ℤ)).card ∈ nathansonBoundedFourIntegerCounts h := by
  set u1 : ℤ := x.1 + x.2.1 + x.2.2 with hu1
  set u2 : ℤ := x.2.1 + x.2.2 with hu2
  set u3 : ℤ := x.2.2 with hu3
  have hne : ¬ (u1 = 0 ∧ u2 = 0 ∧ u3 = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hx0
    have : x.2.2 = 0 := by omega
    have : x.2.1 = 0 := by omega
    have : x.1 = 0 := by omega
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have hu : u1 * a + u2 * (b - a) + u3 * (c - b) = 0 := by
    have := hxr; simp only [nsDot] at this
    rw [hu1, hu2, hu3]; linear_combination this
  have hd1 : 0 < a := ha
  have hd2 : 0 < b - a := by omega
  have hd3 : 0 < c - b := by omega
  -- x is orthogonal to every parametrized triple
  have horth : ∀ s t : ℕ,
      nsDot x (nsTriple u1 u2 u3 s t).1 (nsTriple u1 u2 u3 s t).2.1 (nsTriple u1 u2 u3 s t).2.2 = 0 := by
    intro s t
    simp only [nsTriple]
    rw [ns_dot_gaps, ← hu1, ← hu2, ← hu3]
    exact ns_par_dot_zero u1 u2 u3 a (b - a) (c - b) hd1 hd2 hd3 hu hne s t
  -- relations of (a,b,c) are relations of every parametrized triple
  have hfwd : ∀ s t : ℕ, ∀ y ∈ nsD h, nsDot y a b c = 0 →
      nsDot y (nsTriple u1 u2 u3 s t).1 (nsTriple u1 u2 u3 s t).2.1 (nsTriple u1 u2 u3 s t).2.2 = 0 := by
    intro s t y hy hyr
    have hc := hrank y hy hyr
    exact ns_cross_zero_dot x y hx0 hc (nsTriple u1 u2 u3 s t) (horth s t)
  -- if a non-relation vanishes on a parametrized triple, its two coefficients are not both zero
  have hcoeff : ∀ s t : ℕ, ∀ y ∈ nsD h, nsDot y a b c ≠ 0 →
      nsDot y (nsTriple u1 u2 u3 s t).1 (nsTriple u1 u2 u3 s t).2.1 (nsTriple u1 u2 u3 s t).2.2 = 0 →
      ¬ (nsDot y (nsTriple u1 u2 u3 1 0).1 (nsTriple u1 u2 u3 1 0).2.1 (nsTriple u1 u2 u3 1 0).2.2 = 0 ∧
         nsDot y (nsTriple u1 u2 u3 0 1).1 (nsTriple u1 u2 u3 0 1).2.1 (nsTriple u1 u2 u3 0 1).2.2 = 0) := by
    intro s t y hy hyr _ ⟨k1, k2⟩
    have hcr := ns_span x hx0 u1 u2 u3 hu1 hu2 hu3 a (b - a) (c - b) hd1 hd2 hd3 hu y k1 k2
    by_cases hy0 : y = (0, 0, 0)
    · apply hyr
      rw [hy0]; simp [nsDot]
    · -- cross x y = 0 and y ≠ 0: transfer x·(a,b,c)=0 to y
      apply hyr
      exact ns_cross_zero_dot x y hx0 hcr (a, b, c) hxr
  set M := 12 * h ^ 2 with hM
  -- some coprime pair gives exactly the same relations
  have hex : ∃ p ∈ nsS M, ∀ y ∈ nsD h,
      (nsDot y a b c = 0 ↔
        nsDot y (nsTriple u1 u2 u3 p.1 p.2).1 (nsTriple u1 u2 u3 p.1 p.2).2.1
          (nsTriple u1 u2 u3 p.1 p.2).2.2 = 0) := by
    by_contra hcon
    push Not at hcon
    -- each pair is killed by a non-relation
    have hbad : ∀ p ∈ nsS M, ∃ y ∈ nsD h, nsDot y a b c ≠ 0 ∧
        nsDot y (nsTriple u1 u2 u3 p.1 p.2).1 (nsTriple u1 u2 u3 p.1 p.2).2.1
          (nsTriple u1 u2 u3 p.1 p.2).2.2 = 0 := by
      intro p hp
      obtain ⟨y, hy, hiff⟩ := hcon p hp
      refine ⟨y, hy, ?_⟩
      rcases hiff with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact absurd (hfwd p.1 p.2 y hy k1) k2
      · exact ⟨k1, k2⟩
    classical
    let f : ℕ × ℕ → ℤ × ℤ × ℤ := fun p =>
      if hp : p ∈ nsS M then Classical.choose (hbad p hp) else (0, 0, 0)
    have hf : ∀ p ∈ nsS M, f p ∈ nsD h ∧ nsDot (f p) a b c ≠ 0 ∧
        nsDot (f p) (nsTriple u1 u2 u3 p.1 p.2).1 (nsTriple u1 u2 u3 p.1 p.2).2.1
          (nsTriple u1 u2 u3 p.1 p.2).2.2 = 0 := by
      intro p hp
      simp only [f, dite_eq_left hp]
      exact Classical.choose_spec (hbad p hp)
    have hinj : Set.InjOn f (nsS M) := by
      intro p hp q hq hpq
      have hpS : p ∈ nsS M := hp
      have hqS : q ∈ nsS M := hq
      obtain ⟨hfp, hfpr, hfpT⟩ := hf p hp
      obtain ⟨hfq, hfqr, hfqT⟩ := hf q hq
      have hmem := Finset.mem_filter.1 hpS
      have hmem' := Finset.mem_filter.1 hqS
      simp only [Finset.mem_product, Finset.mem_Icc] at hmem hmem'
      have e1 : nsDot (f p) (nsTriple u1 u2 u3 1 0).1 (nsTriple u1 u2 u3 1 0).2.1 (nsTriple u1 u2 u3 1 0).2.2 * p.1 +
          nsDot (f p) (nsTriple u1 u2 u3 0 1).1 (nsTriple u1 u2 u3 0 1).2.1 (nsTriple u1 u2 u3 0 1).2.2 * p.2 = 0 := by
        rw [nsTriple_linear] at hfpT; linear_combination hfpT
      have e2 : nsDot (f p) (nsTriple u1 u2 u3 1 0).1 (nsTriple u1 u2 u3 1 0).2.1 (nsTriple u1 u2 u3 1 0).2.2 * q.1 +
          nsDot (f p) (nsTriple u1 u2 u3 0 1).1 (nsTriple u1 u2 u3 0 1).2.1 (nsTriple u1 u2 u3 0 1).2.2 * q.2 = 0 := by
        have := hfqT
        rw [← hpq] at this
        rw [nsTriple_linear] at this; linear_combination this
      have hnb := hcoeff p.1 p.2 (f p) hfp hfpr hfpT
      have := ns_form_unique _ _ hnb p.1 p.2 q.1 q.2 hmem.1.1.1 hmem.1.2.1 hmem'.1.1.1 hmem'.1.2.1
        hmem.2 hmem'.2 e1 e2
      exact Prod.ext this.1 this.2
    have hcard : (nsS M).card ≤ (nsD h).card := by
      apply Finset.card_le_card_of_injOn f
      · intro p hp; exact (hf p hp).1
      · exact hinj
    have h1 := nsD_card h
    have h2 := ns_S_lower h hh
    rw [← hM] at h2
    omega
  obtain ⟨p, hp, hker⟩ := hex
  have hmem := Finset.mem_filter.1 hp
  simp only [Finset.mem_product, Finset.mem_Icc] at hmem
  have hs : 1 ≤ p.1 := hmem.1.1.1
  have ht : 1 ≤ p.2 := hmem.1.2.1
  have hsM : p.1 ≤ M := hmem.1.1.2
  have htM : p.2 ≤ M := hmem.1.2.2
  obtain ⟨g1, g2, g3, _, hsum⟩ :=
    nsPar_spec u1 u2 u3 a (b - a) (c - b) hd1 hd2 hd3 hu hne p.1 p.2 hs ht
  have hub := ns_u_bound h x hx
  have hub1 : |u1| ≤ h := by rw [hu1]; exact hub.1
  have hub2 : |u2| ≤ 2 * h := by rw [hu2]; exact hub.2.1
  have hub3 : |u3| ≤ h := by rw [hu3]; exact hub.2.2
  -- bound on the largest entry
  have hbound : (nsTriple u1 u2 u3 p.1 p.2).2.2 ≤ 256 * (h : ℤ) ^ 3 := by
    have hsum' : (nsTriple u1 u2 u3 p.1 p.2).2.2 =
        (nsPar u1 u2 u3 p.1 p.2).1 + (nsPar u1 u2 u3 p.1 p.2).2.1 + (nsPar u1 u2 u3 p.1 p.2).2.2 := by
      simp [nsTriple]
    rw [hsum']
    have habs : |u1| + |u2| + |u3| ≤ 4 * h := by linarith
    have hst : ((p.1 : ℤ) + p.2) ≤ 2 * (M : ℤ) := by
      have : p.1 + p.2 ≤ 2 * M := by omega
      exact_mod_cast this
    have hMq : (M : ℤ) = 12 * (h : ℤ) ^ 2 := by rw [hM]; push_cast; ring
    have hpos : (0 : ℤ) ≤ (p.1 : ℤ) + p.2 := by positivity
    have hA : (0 : ℤ) ≤ |u1| + |u2| + |u3| := by positivity
    have hh0 : (0 : ℤ) ≤ h := by positivity
    have h4 : (2 * (|u1| + |u2| + |u3|)) * ((p.1 : ℤ) + p.2) ≤ (2 * (4 * h)) * (2 * (M : ℤ)) := by
      apply mul_le_mul
      · linarith
      · exact hst
      · exact hpos
      · linarith
    have h5 : (2 * (4 * (h : ℤ))) * (2 * (M : ℤ)) = 192 * (h : ℤ) ^ 3 := by rw [hMq]; ring
    have h6 : (0 : ℤ) ≤ (h : ℤ) ^ 3 := by positivity
    linarith
  apply ns_reduce h a b c (nsTriple u1 u2 u3 p.1 p.2).1 (nsTriple u1 u2 u3 p.1 p.2).2.1
    (nsTriple u1 u2 u3 p.1 p.2).2.2
  · simp only [nsTriple]; omega
  · exact hbound
  · simp only [nsTriple]; omega
  · simp only [nsTriple]; omega
  · exact hker


lemma ns_zero_mem_D (h : ℕ) : ((0, 0, 0) : ℤ × ℤ × ℤ) ∈ nsD h := by
  have h0 : ((0, 0, 0) : ℕ × ℕ × ℕ) ∈ nsDelta h := by
    simp only [nsDelta, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  simp only [nsD, Finset.mem_image, Finset.mem_product]
  exact ⟨((0, 0, 0), (0, 0, 0)), ⟨h0, h0⟩, by simp⟩

/-- Every normalized triple has the same h-fold sumset cardinality as a bounded one. -/
lemma ns_normalized_bounded (h : ℕ) (hh : 0 < h) (a b c : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (nsmulRec h ({0, a, b, c} : Finset ℤ)).card ∈ nathansonBoundedFourIntegerCounts h := by
  by_cases h0 : ∀ y ∈ nsD h, nsDot y a b c = 0 → y = (0, 0, 0)
  · exact ns_case0 h hh a b c h0
  · push Not at h0
    obtain ⟨x, hx, hxr, hx0⟩ := h0
    by_cases h2 : ∃ y ∈ nsD h, nsDot y a b c = 0 ∧ nsCross x y ≠ (0, 0, 0)
    · obtain ⟨y, hy, hyr, hxy⟩ := h2
      exact ns_case2 h hh a b c ha hab hbc x y hx hy hxr hyr hxy
    · push Not at h2
      exact ns_case1 h hh a b c ha hab hbc x hx hx0 hxr (fun y hy hyr => h2 y hy hyr)

theorem wishpool_solution : wishpool_target_prop := by
  intro h hh
  have hset : {t : ℕ | ∃ A : Finset ℤ, A.card = 4 ∧ (nsmulRec h A).card = t} =
      ↑(nathansonBoundedFourIntegerCounts h) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨a, b, c, ha, hab, hbc, heq⟩ := ns_normalize A hA
      rw [heq h]
      exact ns_normalized_bounded h hh a b c ha hab hbc
    · intro ht
      simp only [nathansonBoundedFourIntegerCounts, Finset.mem_image] at ht
      obtain ⟨T, hT, rfl⟩ := ht
      refine ⟨insert 0 T, ?_, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      have h0 : (0 : ℤ) ∉ T := by
        intro h0
        have := hT.1 h0
        simp only [Finset.mem_Icc] at this
        omega
      rw [Finset.card_insert_of_notMem h0, hT.2]
  rw [hset, Set.ncard_coe_finset]

