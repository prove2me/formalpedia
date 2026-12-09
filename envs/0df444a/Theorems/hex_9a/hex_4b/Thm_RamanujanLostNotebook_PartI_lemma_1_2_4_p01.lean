-- Prove2me | Theorems.hex_9a.hex_4b.Thm_RamanujanLostNotebook_PartI_lemma_1_2_4_p01
-- name    : RamanujanLostNotebook.PartI.lemma_1_2_4_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:50.029252+00:00
-- url     : https://prove2.me/theorems/9a4b1d81-2966-43e5-bd12-3b4cb4d8b907
-- title:
--   Prime theta product, nonzero sum of exponents
-- statement:
--   Notation: ramanujanTheta(a,b) is the sum over integer n of a^(n(n+1)/2)*b^(n(n-1)/2); qPochInf(a,z) is the product over nonnegative n of (1-a*z^n); eulerF(z)=qPochInf(z,z). ch1SquareRoot and ch1CubeRoot are principal complex roots, including zero. Prime theta product, nonzero sum of exponents. For all parameters satisfying (a b : ℂ) (h : ‖a * b‖ < 1) (p : ℕ) (hp : Nat.Prime p) (ho : p % 2 = 1) (j k : ℤ) (hjk : ¬ ((p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) (hsum : ¬ (p : ℤ) ∣ j + k) (s : ℕ) (hs : s < p) (hsol : (p : ℤ) ∣ (j + k) * (s : ℤ) + j) (hden : ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s)) (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))) ≠ 0), the assertion is ∏ n ∈ Finset.Icc 1 p, ramanujanTheta ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (j * (n : ℤ)) * a) ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (k * (n : ℤ)) * b) = ramanujanTheta (a ^ (s + 1) * b ^ s) (a ^ (p - s - 1) * b ^ (p - s)) ^ p * ramanujanTheta (a ^ p) (b ^ p) / ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s)) (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))). Differs from the printed source: the theta denominator in the first case is explicitly required nonzero; the print allows parameters where it vanishes. This regular-locus safeguard is ours. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.58e-81 (80 agreeing decimal digits), typed maximum scaled residual 4.58e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the theta denominator in the first case is explicitly required nonzero; the print allows parameters where it vanishes. This regular-locus safeguard is ours. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.58e-81 (80 agreeing decimal digits), typed maximum scaled residual 4.58e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.2.4, p. 14, eq. (1.2.7), first case.

import Mathlib
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem lemma_1_2_4_p01 (a b : ℂ) (h : ‖a * b‖ < 1) (p : ℕ) (hp : Nat.Prime p) (ho : p % 2 = 1) (j k : ℤ) (hjk : ¬ ((p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) (hsum : ¬ (p : ℤ) ∣ j + k) (s : ℕ) (hs : s < p) (hsol : (p : ℤ) ∣ (j + k) * (s : ℤ) + j) (hden : ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s)) (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))) ≠ 0) :
    ∏ n ∈ Finset.Icc 1 p, ramanujanTheta ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (j * (n : ℤ)) * a) ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ (k * (n : ℤ)) * b) = ramanujanTheta (a ^ (s + 1) * b ^ s) (a ^ (p - s - 1) * b ^ (p - s)) ^ p * ramanujanTheta (a ^ p) (b ^ p) / ramanujanTheta (a ^ (p * (s + 1)) * b ^ (p * s)) (a ^ (p * (p - s - 1)) * b ^ (p * (p - s))) := by sorry
end RamanujanLostNotebook.PartI
