-- Prove2me | Theorems.hex_c9.hex_2e.Thm_WindTurbineReversalV2_convex_order_monotonicity
-- name    : WindTurbineReversalV2.convex_order_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:49.613982+00:00
-- url     : https://prove2.me/theorems/c92ece7d-2b2b-502f-aeb6-8a4696091fee
-- title:
--   Convex order monotonicity: Theorem 3 (Exact Convex-Order Monotonicity for Convex Differential Curves)
-- statement:
--   Theorem 3 (Exact Convex-Order Monotonicity for Convex Differential Curves).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.convex_order_monotonicity` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L213-L226

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.convex_order_monotonicity (w1 v1 w2 v2 knots jumps : Nat → Int) (d0 s0 : Int) (n1 n2 m : Nat)
    (hW : totW w1 n1 = totW w2 n2)
    (hM : wSum w1 v1 n1 = wSum w2 v2 n2)
    (hconv : ∀ j, j < m → 0 ≤ jumps j)
    (hcx : ∀ j, j < m → wSum w1 (fun i => ipos (v1 i - knots j)) n1 ≤
                        wSum w2 (fun i => ipos (v2 i - knots j)) n2) :
    wSum w1 (fun i => hingeEval d0 s0 knots jumps m (v1 i)) n1 ≤
    wSum w2 (fun i => hingeEval d0 s0 knots jumps m (v2 i)) n2 := by sorry
