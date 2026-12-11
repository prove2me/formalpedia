-- Prove2me | Theorems.hex_7c.hex_0f.Thm_WindTurbineReversalV2_sam_nd_mn_exact_reversal_brackets
-- name    : WindTurbineReversalV2.sam_nd_mn_exact_reversal_brackets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:17.889551+00:00
-- url     : https://prove2.me/theorems/7c0f1bfc-5708-5307-8649-844723ab5b0e
-- title:
--   Sam nd mn exact reversal brackets: Theorem 15 (Exact Reversal Brackets on North Dakota & Minnesota — Zero Axioms):
-- statement:
--   Theorem 15 (Exact Reversal Brackets on North Dakota & Minnesota — Zero Axioms):
--       Certifies exact 2-decimal brackets for exact hourly and 4-mean plug-in gaps on ND & MN,
--       confirming strict sign reversal (`exact < 0 < plug`) on both sites.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.sam_nd_mn_exact_reversal_brackets` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L709-L717

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.sam_nd_mn_exact_reversal_brackets :
    qLt ⟨-1336, 100, by decide⟩ qNdExact ∧ qLt qNdExact ⟨-1335, 100, by decide⟩ ∧
    qLt ⟨1697, 100, by decide⟩ qNdPlug ∧ qLt qNdPlug ⟨1698, 100, by decide⟩ ∧
    qLt ⟨-1325, 100, by decide⟩ qMnExact ∧ qLt qMnExact ⟨-1324, 100, by decide⟩ ∧
    qLt ⟨1504, 100, by decide⟩ qMnPlug ∧ qLt qMnPlug ⟨1505, 100, by decide⟩ := by sorry
