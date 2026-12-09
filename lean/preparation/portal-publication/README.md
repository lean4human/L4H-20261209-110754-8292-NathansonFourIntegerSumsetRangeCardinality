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
