-- Prove2me | Theorems.hex_d3.hex_cd.Thm_QuadraturePeanoGrussEuler_disc_convex_slope_mono
-- name    : QuadraturePeanoGrussEuler.disc_convex_slope_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:16:33.956939+00:00
-- url     : https://prove2.me/theorems/d3cd927b-2203-581a-a85d-6e69c0c3c6b7
-- title:
--   Disc convex slope mono (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.disc_convex_slope_mono` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1056-L1071

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.disc_convex_slope_mono (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) :
    ∀ a b : Nat, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b := by sorry
