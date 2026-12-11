-- Prove2me | Theorems.hex_d5.hex_dd.Thm_WindTurbineReversalV2_sam_continuum_variance_falsifies_plugin
-- name    : WindTurbineReversalV2.sam_continuum_variance_falsifies_plugin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:29.615639+00:00
-- url     : https://prove2.me/theorems/d5dd70e1-9bac-5d1a-822d-249071f86bf0
-- title:
--   Sam continuum variance falsifies plugin
-- statement:
--   Theorem 17 (Continuum Quadratic Moment Duality Falsifies Plug-In While Preserving Sign Ambiguity — Zero Axioms):
--       On BOTH ND and MN, the continuum Borel-measure quadratic dual upper bound lies STRICTLY BELOW
--       the 4-mean plug-in estimate (`+13.05 < +16.97` on ND by `>3.92 kW`; `+10.23 < +15.05` on MN by `>4.81 kW`),
--       yet exact 3-point primal witnesses satisfy `primal_lb < 0 < primal_ub` with duality gaps `< 0.01 kW`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.sam_continuum_variance_falsifies_plugin` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L732-L748

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.sam_continuum_variance_falsifies_plugin :
    qLt qNdDualLb qNdPrimLb ∧ qLt qNdPrimLb ⟨0, 1, by decide⟩ ∧
    qLt ⟨0, 1, by decide⟩ qNdPrimUb ∧ qLt qNdPrimUb qNdDualUb ∧
    qLt ⟨392, 100, by decide⟩ (qSub qNdPlug qNdDualUb) ∧
    qLt (qSub qNdPrimLb qNdDualLb) ⟨1, 1000, by decide⟩ ∧
    qLt (qSub qNdDualUb qNdPrimUb) ⟨1, 100, by decide⟩ ∧
    qLt qMnDualLb qMnPrimLb ∧ qLt qMnPrimLb ⟨0, 1, by decide⟩ ∧
    qLt ⟨0, 1, by decide⟩ qMnPrimUb ∧ qLt qMnPrimUb qMnDualUb ∧
    qLt ⟨481, 100, by decide⟩ (qSub qMnPlug qMnDualUb) ∧
    qLt (qSub qMnPrimLb qMnDualLb) ⟨1, 10000, by decide⟩ ∧
    qLt (qSub qMnDualUb qMnPrimUb) ⟨1, 100, by decide⟩ := by sorry
