# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Granvik’s Möbius diagonal and Mertens row conjectures for OEIS A192763

## Original statement

    Let $T(n,k)$ be the symmetric array of rational numbers in OEIS A192763 defined by the following recurrence from Michael Somos’s Mathematica and PARI programs. For positive indices, the initial values and the border recurrence are
    $$
    T(1,1)=1,\qquad T(2,1)=T(1,2)=2,
    $$
    $$
    T(n,1)=T(n-1,1)+\frac{-T(n-1,1)-\sum_{i=2}^{n-1}T(n,i)}{n+1}\qquad(n\geq 3).
    $$
    For $n>k\geq 2$, define
    $$
    T(n,k)=T\bigl(k,1+((n-1)\bmod k)\bigr),
    $$
    and for $n\geq 2$, define
    $$
    T(n,n)=-\sum_{i=1}^{n-1}T(n,i).
    $$
    Use $T(n,k)=T(k,n)$ for $1\leq n<k$. Let $\mu$ be the Möbius function and let $M(k)=\sum_{j=1}^k\mu(j)$ be the Mertens function. Prove both conjectures of Granvik:
    
    1. For every positive integer $n$, $T(n,n)=n\mu(n)$.
    2. For every integer $k\geq 2$, $T(1,k)=2+M(k)$.

## Source or original work

    Mats Granvik, The On-Line Encyclopedia of Integer Sequences, A192763 (2011). OEIS A192763, COMMENTS, the first two sentences. The array is fixed by the corner-one programs in MATHEMATICA and PROG (Michael Somos, 19 July 2011), agreeing with the Granvik–Gérard program (10 July 2011).

## Definitions and assumptions

    The array is indexed by positive integers and calculated using exact rational arithmetic. The formal array is extended by $T(n,0)=T(0,k)=0$ for natural-number indices. The normalization $T(1,1)=1$ is that of both published programs and the displayed example.
