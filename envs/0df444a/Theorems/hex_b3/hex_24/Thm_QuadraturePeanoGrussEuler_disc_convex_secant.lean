-- Prove2me | Theorems.hex_b3.hex_24.Thm_QuadraturePeanoGrussEuler_disc_convex_secant
-- name    : QuadraturePeanoGrussEuler.disc_convex_secant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:18:25.982622+00:00
-- url     : https://prove2.me/theorems/b324e4bb-50cb-5297-8835-d9b273e96204
-- title:
--   Disc convex secant (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.disc_convex_secant` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1108-L1139

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.disc_convex_secant (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k)
    (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ((c : Int) - (a : Int)) * f b ≤ ((c : Int) - (b : Int)) * f a + ((b : Int) - (a : Int)) * f c := by sorry
