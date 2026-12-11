-- Prove2me | Theorems.hex_49.hex_2c.Thm_WindTurbineReversalV2_quad_nonneg_convex_exterior_vertex
-- name    : WindTurbineReversalV2.quad_nonneg_convex_exterior_vertex
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:09.14141+00:00
-- url     : https://prove2.me/theorems/492c2dbe-b57a-5e1a-809d-d84d34d65e13
-- title:
--   Quad nonneg convex exterior vertex: Theorem 13c (Convex Quadratic Exterior-Vertex Monotonicity on `[u0, u1]` — Continuum Certificate):
-- statement:
--   Theorem 13c (Convex Quadratic Exterior-Vertex Monotonicity on `[u0, u1]` — Continuum Certificate):
--       For `A > 0`, if the vertex lies left of `u0` (`2*A*u0 + B >= 0`) and `f(u0) >= 0`, then `f(v) >= 0`
--       for ALL `v >= u0`; symmetrically, if the vertex lies right of `u1` (`2*A*u1 + B <= 0`) and
--       `f(u1) >= 0`, then `f(v) >= 0` for ALL `v <= u1`. Together with T13a and T13b, this exhausts
--       ALL 410/410 quadratic-dual affine segments!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.quad_nonneg_convex_exterior_vertex` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L631-L654

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.quad_nonneg_convex_exterior_vertex (A B C u0 u1 v : Int)
    (hA : 0 < A) (hv1 : u0 ≤ v) (hv2 : v ≤ u1)
    (hf0 : 0 ≤ A * u0 * u0 + B * u0 + C)
    (hf1 : 0 ≤ A * u1 * u1 + B * u1 + C)
    (hext : 0 ≤ 2 * A * u0 + B ∨ 2 * A * u1 + B ≤ 0) :
    0 ≤ A * v * v + B * v + C := by sorry
