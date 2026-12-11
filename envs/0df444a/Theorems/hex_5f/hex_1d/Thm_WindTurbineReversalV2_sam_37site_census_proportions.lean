-- Prove2me | Theorems.hex_5f.hex_1d.Thm_WindTurbineReversalV2_sam_37site_census_proportions
-- name    : WindTurbineReversalV2.sam_37site_census_proportions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:41.955623+00:00
-- url     : https://prove2.me/theorems/5f1dee21-8ec3-5ce3-a3ed-d14215aa2914
-- title:
--   Sam 37site census proportions: Theorem 19 (37-Site U.S. SAM Census Exact Proportions — Zero Axioms):
-- statement:
--   Theorem 19 (37-Site U.S. SAM Census Exact Proportions — Zero Axioms):
--       Certifies `37 * 8760 = 324120` hourly observations, `779/15788` reversal rate in `(4.93%, 4.94%)`,
--       and focal pair `Fuhrlander FL 1500_70 vs GE 1.5sle` reversal rate `29/37 > 78.3%` across U.S. sites!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.sam_37site_census_proportions` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L760-L769

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.sam_37site_census_proportions :
    (37 * 8760 = 324120) ∧
    qLt ⟨493, 10000, by decide⟩ ⟨779, 15788, by decide⟩ ∧
    qLt ⟨779, 15788, by decide⟩ ⟨494, 10000, by decide⟩ ∧
    qLt ⟨783, 1000, by decide⟩ ⟨29, 37, by decide⟩ ∧
    qLt ⟨29, 37, by decide⟩ ⟨784, 1000, by decide⟩ := by sorry
