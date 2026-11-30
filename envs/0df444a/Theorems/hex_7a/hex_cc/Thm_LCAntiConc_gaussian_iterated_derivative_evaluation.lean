-- Prove2me | Theorems.hex_7a.hex_cc.Thm_LCAntiConc_gaussian_iterated_derivative_evaluation
-- name    : LCAntiConc.gaussian_iterated_derivative_evaluation
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T09:13:53.75214+00:00
-- url     : https://prove2.me/theorems/7acc1601-aa88-5c35-a35c-4086577578f5
-- title:
--   Gaussian-weighted pointwise bound for polynomial derivatives
-- statement:
--   For a real polynomial of degree at most N, its r-th derivative squared at any real t, multiplied by exp(-t²/2), is bounded by 2 sqrt(N+1) (N+1)^r times the Gaussian-weighted squared integral of the original polynomial. The case r=0 is the Gaussian evaluation estimate used in Appendix C.1 at a=1/2. The derivative extension follows from the Hermite derivative lowering relation.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, §C.1, Eq. (C.2), manuscript p. 47 (PDF p. 49), Gaussian case at a=1/2 when r=0; https://prove2.me/theorems/39e58224-b9c6-42b9-bb52-0d4c502a40be. Derivative extension uses probabilists' Hermite lowering: https://dlmf.nist.gov/18.9.E27 and normalization in DLMF Table 18.3.1.

import Mathlib

namespace LCAntiConc

open MeasureTheory

theorem gaussian_iterated_derivative_evaluation
    (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ N) (r : ℕ) (t : ℝ) :
    ((⇑Polynomial.derivative)^[r] p).eval t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤
      2 * Real.sqrt ((N : ℝ) + 1) *
        (((N : ℝ) + 1) ^ r * (∫ x : ℝ, p.eval x ^ 2 * Real.exp (-(x ^ 2 / 2)))) := by sorry

end LCAntiConc
