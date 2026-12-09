# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nathanson’s Problem 10 on the number of h-fold sumset sizes for four integers

## Original statement

    Let $h$ be a positive integer. For a four-element set $A\subseteq\mathbb Z$, write $hA$ for the set of sums of exactly $h$ elements of $A$, allowing repetition. Let $R_{\mathbb Z}(h,4)=\{|hA|:A\subseteq\mathbb Z,\ |A|=4\}$. The final question of Problem 10 asks for $|R_{\mathbb Z}(h,4)|$.
    
    Put $B_h=256h^3$. For each triple $1\le a<b<c\le B_h$, start with $S_0(a,b,c)=\{0\}$ and compute
    $$
    S_{j+1}=S_j\cup(S_j+a)\cup(S_j+b)\cup(S_j+c)\qquad(0\le j<h),
    $$
    where $S_j+u=\{s+u:s\in S_j\}$. The exact count for every $h\ge 1$ is
    $$
    |R_{\mathbb Z}(h,4)|=
    \bigl|\{\,|S_h(a,b,c)|:1\le a<b<c\le B_h\,\}\bigr|.
    $$
    The right side is computed by recording the size from each triple and counting each distinct recorded size once.

## Source or original work

    Melvyn B. Nathanson, Problems in additive number theory, VI: Sizes of sumsets of finite sets, Acta Mathematica Hungarica 176 (2025), 498–521, arXiv:2411.02365v5. §6, Problem 10, final sentence, printed p. 16. The bounded count follows from the coordinate bound of Noah Kravitz and Melvyn B. Nathanson, stated as Theorem 7 of arXiv:2603.15556v4, §7, p. 6.

## Definitions and assumptions

    The original set has four distinct integer elements. A summand may be used more than once. Both the inner sumset size and the outer count discard duplicates. The bound $B_h$ includes its endpoint.

## Source attribution

Authors: Melvyn B. Nathanson

Location: arXiv:2411.02365v5, §6, Problem 10, printed p. 16, final sentence asking for the cardinality of the set of sizes.

Registration kind: `open-question`

Melvyn B. Nathanson posed both questions in Problem 10. Theorem 5 of the source determines the double-sumset range, and Theorem 8 gives R_Z(3,4) = {10} ∪ [12,20]. The bounded-count answer used here follows from later work: Theorem 7 of arXiv:2603.15556v4 attributes the coordinate bound to Noah Kravitz and Melvyn B. Nathanson and cites Nathanson, J. Number Theory 281 (2026), 321–343. For h ≥ 2, every attainable size has a four-element representative in [0,N] with N < 256h³. Translating it to minimum zero preserves the size. Conversely every enumerated triple gives such an integer set. For h = 1 the only size is 4, also realized by {0,1,2,3}.

Previous manuscript commit: `8cbe14a75cedfc999824ac71e61a3a4e5d70dce3`

## 中文题面

设 $h$ 为正整数。对四元整数集 $A\subseteq\mathbb Z$，令 $hA$ 为从 $A$ 中恰取 $h$ 个元素相加得到的所有和组成的集合，允许重复取同一个元素。令 $R_{\mathbb Z}(h,4)=\{|hA|:A\subseteq\mathbb Z,\ |A|=4\}$。第 10 题末问求 $|R_{\mathbb Z}(h,4)|$。

令 $B_h=256h^3$。对每个满足 $1\le a<b<c\le B_h$ 的整数三元组，从 $S_0(a,b,c)=\{0\}$ 开始递推
$$
S_{j+1}=S_j\cup(S_j+a)\cup(S_j+b)\cup(S_j+c)\qquad(0\le j<h),
$$
其中 $S_j+u=\{s+u:s\in S_j\}$。对每个 $h\ge 1$，精确计数为
$$
|R_{\mathbb Z}(h,4)|=
\bigl|\{\,|S_h(a,b,c)|:1\le a<b<c\le B_h\,\}\bigr|.
$$
计算右侧时，记录每个三元组得到的大小，然后将不同的记录值各计一次。
