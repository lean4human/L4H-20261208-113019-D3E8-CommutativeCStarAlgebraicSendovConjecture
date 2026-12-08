# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Commutative C*-algebraic Sendov conjecture (Conjecture 2.4)

## Original statement

    Let $A$ be a unital commutative complex $C^*$-algebra. Assume that its set $G(A)$ of invertible elements is dense in the norm topology. Write the closed unit disc centered at $c\in A$ as
    
    $$
    D^*(c,1)=\{z\in A:(z-c)(z-c)^*\le 1_A\}.
    $$
    
    Let $n\in\mathbb{N}\setminus\{1\}$ and take the monic polynomial in $A[z]$ given by
    
    $$
    P(z)=\prod_{j=1}^{n}(z-a_j),\qquad a_j\in D^*(0,1).
    $$
    
    For $n\ge 2$, suppose its derivative splits over $A$ with roots $b_1,\ldots,b_{n-1}\in D^*(0,1)$, counted with multiplicity, so that
    
    $$
    P'(z)=n\prod_{k=1}^{n-1}(z-b_k).
    $$
    
    Suppose also that for every $k$ there are positive elements $w_{k1},\ldots,w_{kn}\in A$ with
    
    $$
    b_k=\sum_{j=1}^{n}w_{kj}a_j,\qquad \sum_{j=1}^{n}w_{kj}=1_A. \tag{1}
    $$
    
    For every $a_j$, must there exist $b\in A$ with $P'(b)=0$ and $b\in D^*(a_j,1)$?

## Source or original work

    K. Mahesh Krishna, arXiv:2203.06916v1, §2, pp. 2–3. Conjecture 2.4 appears on p. 3, the unit-disc convention is in Definition 2.3, and the hypotheses refer to the first paragraph of §2 and equation (1) on p. 2.

## Definitions and assumptions

    The disc inequality and the positivity of the weights use the $C^*$-order. Zero is allowed as a positive weight. Definition 2.3 uses the bound $\sqrt{r}\,1_A$ for general $r>0$. At $n=0$, the empty product gives $P=1_A$ and the conclusion is vacuous. The Lean target uses $C^*$-algebras in Lean's $\mathrm{Type}\,0$.
