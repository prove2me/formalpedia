-- Prove2me | Theorems.hex_d8.hex_ad.Thm_RamanujanLostNotebook_PartI_lemma_1_4_2_p01
-- name    : RamanujanLostNotebook.PartI.lemma_1_4_2_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:37.203038+00:00
-- url     : https://prove2.me/theorems/d8ada591-e853-4911-9d56-c202b91101ee
-- title:
--   Five-factor cyclotomic quadratic product
-- statement:
--   Notation: ramanujanTheta(a,b) is the sum over integer n of a^(n(n+1)/2)*b^(n(n-1)/2); qPochInf(a,z) is the product over nonnegative n of (1-a*z^n); eulerF(z)=qPochInf(z,z). ch1SquareRoot and ch1CubeRoot are principal complex roots, including zero. Five-factor cyclotomic quadratic product. For all parameters satisfying (t : ℂ) (ht : t.re < 0) (n : ℕ) (hn : 0 < n) (h5 : ¬ 5 ∣ n), the assertion is (∏ j ∈ Finset.range 5, (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)) ^ (n * j) * (Complex.exp (t / 5)) ^ n + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)) ^ (2 * n * j) * (Complex.exp (t / 5)) ^ (2 * n))) = (1 - (Complex.exp t) ^ n) ^ 2. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.51e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.51e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.51e-80 (79 agreeing decimal digits), typed maximum scaled residual 1.51e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.4.2, p. 22, unnumbered.

import Mathlib

namespace RamanujanLostNotebook.PartI
theorem lemma_1_4_2_p01 (t : ℂ) (ht : t.re < 0) (n : ℕ) (hn : 0 < n) (h5 : ¬ 5 ∣ n) :
    (∏ j ∈ Finset.range 5, (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)) ^ (n * j) * (Complex.exp (t / 5)) ^ n + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)) ^ (2 * n * j) * (Complex.exp (t / 5)) ^ (2 * n))) = (1 - (Complex.exp t) ^ n) ^ 2 := by sorry
end RamanujanLostNotebook.PartI
