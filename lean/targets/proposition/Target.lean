import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

open scoped Pointwise

/-- Compute the distinct counts on four-element sets with minimum zero and
largest element at most `256 * h³`. -/
def nathansonBoundedFourIntegerCounts (h : ℕ) : Finset ℕ :=
  ((Finset.Icc (1 : ℤ) (256 * (h : ℤ) ^ 3)).powersetCard 3).image
    (fun T => (nsmulRec h (insert 0 T)).card)

/-- The cardinality part of Problem 10, expressed as a bounded count. -/
def wishpool_target_prop : Prop :=
  ∀ h : ℕ, 0 < h →
    Set.ncard {t : ℕ | ∃ A : Finset ℤ, A.card = 4 ∧ (nsmulRec h A).card = t} =
      (nathansonBoundedFourIntegerCounts h).card
