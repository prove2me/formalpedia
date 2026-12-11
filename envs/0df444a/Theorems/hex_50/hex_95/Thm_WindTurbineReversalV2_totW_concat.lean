-- Prove2me | Theorems.hex_50.hex_95.Thm_WindTurbineReversalV2_totW_concat
-- name    : WindTurbineReversalV2.totW_concat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:42.135898+00:00
-- url     : https://prove2.me/theorems/50955bc6-925d-5540-a60f-3b2bc889bd48
-- title:
--   Tot W concat (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.totW_concat` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L493-L514

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.totW_concat (w1 w2 : Nat → Int) (n1 n2 : Nat) :
    totW (concatSeq w1 w2 n1) (n1 + n2) = totW w1 n1 + totW w2 n2 := by sorry
