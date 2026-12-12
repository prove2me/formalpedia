-- Prove2me | Theorems.hex_9a.hex_d0.Thm_QuadraturePeanoGrussEuler_bernoulli_trapezoid_kernels_positive_w
-- name    : QuadraturePeanoGrussEuler.bernoulli_trapezoid_kernels_positive_w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:17:22.485149+00:00
-- url     : https://prove2.me/theorems/9ad08e3e-9058-5b27-8e9d-310ebef5e579
-- title:
--   Bernoulli trapezoid kernels positive w: **Theorem 19** (`bernoulli_trapezoid_kernels_positive_w`):
-- statement:
--   **Theorem 19** (`bernoulli_trapezoid_kernels_positive_w`):
--       Exact factored positivity certificates in `W = p*(q - p) ≥ 0` (`t = p/q ∈ [0, 1]`, `q > 0`)
--       for the Euler-Maclaurin trapezoid Bernoulli kernels `(-1)^k * (B_{2k}(t) - B_{2k})`
--       through order `2k = 8` (`k = 1, 2, 3, 4`):
--       `-(B_2(t)-B_2) = w`, `B_4(t)-B_4 = w^2`, `-(B_6(t)-B_6) = w^2*(2w+1)/2`,
--       `B_8(t)-B_8 = w^2*(3w^2+4w+2)/3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuadraturePeanoGrussEuler.bernoulli_trapezoid_kernels_positive_w` from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L801-L830

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.bernoulli_trapezoid_kernels_positive_w (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    let W := p * (q - p);
    -(p ^ 2 - p * q) = W ∧
    p ^ 4 - 2 * p ^ 3 * q + p ^ 2 * q ^ 2 = W ^ 2 ∧
    -(2 * p ^ 6 - 6 * p ^ 5 * q + 5 * p ^ 4 * q ^ 2 - p ^ 2 * q ^ 4) = W ^ 2 * (2 * W + q ^ 2) ∧
    3 * p ^ 8 - 12 * p ^ 7 * q + 14 * p ^ 6 * q ^ 2 - 7 * p ^ 4 * q ^ 4 + 2 * p ^ 2 * q ^ 6
      = W ^ 2 * (3 * W ^ 2 + 4 * W * q ^ 2 + 2 * q ^ 4) ∧
    0 ≤ W ∧
    0 ≤ W ^ 2 * (2 * W + q ^ 2) ∧
    0 ≤ W ^ 2 * (3 * W ^ 2 + 4 * W * q ^ 2 + 2 * q ^ 4) := by sorry
