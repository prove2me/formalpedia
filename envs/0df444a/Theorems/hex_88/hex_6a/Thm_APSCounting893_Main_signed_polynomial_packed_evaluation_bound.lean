-- Prove2me | Theorems.hex_88.hex_6a.Thm_APSCounting893_Main_signed_polynomial_packed_evaluation_bound
-- name    : APSCounting893.Main.signed_polynomial_packed_evaluation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:50:45.814138+00:00
-- url     : https://prove2.me/theorems/886ab07a-5d68-5eda-9843-a628cc5b8414
-- title:
--   Size of an offset Kronecker packed evaluation
-- statement:
--   Let $p\in\mathbb Z[Z]$ have degree less than $N$, and let $B>1$ and $H\ge0$ be integers. Suppose that each coefficient $c_i$ with $0\le i<N$ satisfies $0\le c_i+H<B$. The offset evaluation
--   $$W=p(B)+H\sum_{i=0}^{N-1}B^i$$
--   satisfies
--   $$0\le W<B^N.$$
--   Thus when $B=2^b$, the nonnegative integer packing all shifted coefficients has at most $bN$ binary digits. This provides the numerical reconstruction bound for the source's Kronecker reduction of coefficient-bit access to integer-circuit bit access.
-- source:
--   Derived size bound for the Kronecker substitution in Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The offset turns bounded signed coefficients into ordinary radix digits.

import Mathlib
set_option autoImplicit false

theorem APSCounting893.Main.signed_polynomial_packed_evaluation_bound
    (p : Polynomial ℤ) (B H N : ℕ) (hB : 1 < B) (hN : p.natDegree < N)
    (hLower : ∀ i < N,-(H : ℤ) ≤ p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ) < (B : ℤ)) :
    let W : ℤ := p.eval (B : ℤ)+(H : ℤ)*∑ i ∈ Finset.range N,(B : ℤ)^i
    0 ≤ W ∧ W.toNat < B^N := by sorry
