-- Prove2me | Theorems.hex_91.hex_72.Thm_APSCounting893_Main_hab_crt_quotient_approximation_and_correction
-- name    : APSCounting893.Main.hab_crt_quotient_approximation_and_correction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:47:02.702026+00:00
-- url     : https://prove2.me/theorems/9172bb94-2c60-548a-ae71-2aea1fbb9643
-- title:
--   The auxiliary CRT quotient approximates a dyadic quotient within one
-- statement:
--   Let $n,M,X$ be natural numbers with $0\le X<M$ and $M>0$. Let $A_i,B_i$ be natural numbers indexed by $0\le i<n$, with $A_i\ge2^nM$ and $2B_i=A_i+1$. Set $N=X\prod_{i<n}B_i$ and $D=\prod_{i<n}A_i$. Then
--   $$
--   \frac X{2^n}\le\frac ND<\frac X{2^n}+1.
--   $$
--   Writing $Q=\lfloor N/D\rfloor$, the exact dyadic quotient is recovered by
--   $$
--   \left\lfloor\frac X{2^n}\right\rfloor=
--   \begin{cases}Q-1&\text{if }X<Q2^n,\\ Q&\text{otherwise.}\end{cases}
--   $$
--   All fractions in the first display are rational numbers; the quotients in the second display are natural-number floors. This is the approximation and correction step of CRT-to-binary conversion, with a quantitative sufficient-size choice for the auxiliary blocks. It includes $X=0$ and $n=0$.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; sufficient-size variant for the coefficient-access simulator of Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Mathlib
set_option autoImplicit false

theorem APSCounting893.Main.hab_crt_quotient_approximation_and_correction (n M X : ℕ) (hM : 0<M) (hX : X<M)
    (A B : Fin n → ℕ) (hA : ∀ i,2^n*M≤A i) (hB : ∀ i,2*B i=A i+1) :
    let N := X*(∏ i,B i)
    let D := ∏ i,A i
    (X : ℚ)/(2 : ℚ)^n≤(N : ℚ)/D ∧
      (N : ℚ)/D<(X : ℚ)/(2 : ℚ)^n+1 ∧
      X/2^n=if X<(N/D)*2^n then N/D-1 else N/D := by sorry
