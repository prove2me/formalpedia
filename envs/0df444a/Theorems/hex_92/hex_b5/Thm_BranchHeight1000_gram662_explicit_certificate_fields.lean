-- Prove2me | Theorems.hex_92.hex_b5.Thm_BranchHeight1000_gram662_explicit_certificate_fields
-- name    : BranchHeight1000.gram662_explicit_certificate_fields
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-11-17T23:18:15.995568+00:00
-- url     : https://prove2.me/theorems/92b5c1dd-62d7-458d-a872-04faee946634
-- title:
--   Explicit numerical certificate fields for Gram point 662
-- statement:
--   Let
--   \[S_M(w)=(w-\tfrac12)\log w-w+\tfrac12\log(2\pi)+\sum_{k=1}^{M}\frac{B_{2k}}{2k(2k-1)}w^{1-2k},\]
--   where \(B_j\) are the Bernoulli numbers and the complex logarithm is principal. Set
--   \[A(t)=\operatorname{Im}S_2(\tfrac14+\tfrac{it}{2})-\tfrac t2\log\pi,\qquad E(t)=\frac{60}{\pi^4}(\tfrac1{16}+\tfrac{t^2}{4})^{-2}.\]
--   For \(a=1017.79497\) and \(b=1017.79500\), the exact inequalities
--   \[662\pi-A(a)>E(a),\qquad A(b)-662\pi>E(b)\]
--   hold. The endpoints are nonnegative and both truncation orders equal the positive integer 2. These are the six numerical fields of the Gram-point certificate at index 662. This local certificate is one component of the height-1000 verification; it does not by itself certify all zeros in that range or imply the Riemann hypothesis.
-- source:
--   Salvatore Mercuri and Bhavik Mehta, smmercuri/zeta commit 3dab6480a82f1bfc5de0a59550e279cf50490033, Zeta/Certificate/GramPoint and Gram numerical data; Apache-2.0. Ordinary proof export and sharing by Desenvolvimento RH.

import Mathlib
open scoped BigOperators

theorem BranchHeight1000.gram662_explicit_certificate_fields :
  let S : ℕ → ℂ → ℂ := fun M w =>
    (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * (Real.log (2 * Real.pi) : ℂ)
    + ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ))
  let A : ℕ → ℕ → ℝ → ℝ := fun M N t =>
    (S M (1 / 4 + Complex.I * (t / 2) + N)
      - ∑ j ∈ Finset.range N, Complex.log (1 / 4 + Complex.I * (t / 2) + j)).im
      - t / 2 * Real.log Real.pi
  let E : ℕ → ℕ → ℝ → ℝ := fun M N t =>
    (Nat.factorial (2 * M + 1) : ℝ) * 2 ^ (2 * M + 1) / (2 * M * (2 * Real.pi) ^ (2 * M))
    * ((1 / 4 + N) ^ 2 + (t / 2) ^ 2 : ℝ) ^ (-(M : ℤ))
  (0 ≤ (1017.79497 : ℝ)) ∧ (0 ≤ (1017.79500 : ℝ)) ∧
  (0 < (2 : ℕ)) ∧ (0 < (2 : ℕ)) ∧
  (662 * Real.pi - A 2 0 1017.79497 > E 2 0 1017.79497) ∧
  (A 2 0 1017.79500 - 662 * Real.pi > E 2 0 1017.79500) := by sorry
