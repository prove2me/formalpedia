-- Prove2me | Theorems.hex_72.hex_cd.Thm_QuadraturePeanoGrussEuler_disc_convex_upper_slope
-- name    : QuadraturePeanoGrussEuler.disc_convex_upper_slope
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:17:52.832697+00:00
-- url     : https://prove2.me/theorems/72cd92a0-aee8-5233-bf7b-d590c6c137a1
-- title:
--   Disc convex upper slope (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.disc_convex_upper_slope` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1085-L1106

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.disc_convex_upper_slope (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) (a : Nat) :
    ∀ d : Nat, f (a + d) - f a ≤ (d : Int) * (f (a + d) - f (a + d - 1)) := by sorry
