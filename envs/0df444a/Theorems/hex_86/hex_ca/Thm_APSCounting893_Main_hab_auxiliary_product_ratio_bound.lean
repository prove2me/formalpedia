-- Prove2me | Theorems.hex_86.hex_ca.Thm_APSCounting893_Main_hab_auxiliary_product_ratio_bound
-- name    : APSCounting893.Main.hab_auxiliary_product_ratio_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:15.250384+00:00
-- url     : https://prove2.me/theorems/86cacfc5-aa13-4118-b34e-63eba8d629cd
-- title:
--   Quantitative product bound for large auxiliary CRT blocks
-- statement:
--   Let $n,M$ be natural numbers with $M>0$, and let $A_0,\ldots,A_{n-1}$ be natural numbers satisfying $A_i\ge 2^n M$. Then
--   $$
--   1\le\prod_{i=0}^{n-1}\left(1+\frac1{A_i}\right)<1+\frac1M.
--   $$
--   This quantitative bound supplies the multiplicative error estimate in the CRT-to-binary reconstruction argument. Choosing larger consecutive-prime blocks gives the displayed sufficient size condition without a separate logarithmic restriction on the number of blocks. The empty product is included.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Quantitative sufficient-size variant of the auxiliary-product estimate, used for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Mathlib
set_option autoImplicit false

theorem APSCounting893.Main.hab_auxiliary_product_ratio_bound (n M : ℕ) (hM : 0<M) (A : Fin n → ℕ)
    (hA : ∀ i,2^n*M≤A i) :
    1≤(∏ i : Fin n,(1+(A i : ℚ)⁻¹)) ∧
      (∏ i : Fin n,(1+(A i : ℚ)⁻¹))<1+(M : ℚ)⁻¹ := by sorry
