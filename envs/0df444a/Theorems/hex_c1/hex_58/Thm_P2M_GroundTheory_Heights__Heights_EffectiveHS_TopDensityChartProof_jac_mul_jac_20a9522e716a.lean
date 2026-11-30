-- Prove2me | Theorems.hex_c1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_TopDensityChartProof_jac_mul_jac_20a9522e716a
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_TopDensityChartProof_jac_mul_jac_20a9522e716a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:17:46.3394+00:00
-- url     : https://prove2.me/theorems/c1589317-3014-5be8-a5d1-ff46afb54281
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Top Density Chart Proof jac mul jac 20a9522e716a: P2 M Ground Theory Heights  Heights Effective HS Top Density Chart Proof jac mul jac 20a9522e716a
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Top Density Chart Proof jac mul jac 20a9522e716a construction uses the P2 M Ground Theory Heights  Heights Effective HS Top Density Chart Proof jac mul jac 20a9522e716a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PTopDensityChart.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PTopDensityChart.lean#L18-L43

import Mathlib
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_c2.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PTopDensityChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.TopDensityChartProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_TopDensityChartProof_jac_mul_jac_20a9522e716a (A : FinHolAtlas D U) (j c : Fin A.n) {x : U}
    (hx : x ∈ (A.chart j).source ∩ (A.chart c).source) : jac A j c x * jac A c j x = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«TopDensityChartProof».«jac_mul_jac» := P2M_GroundTheory_Heights__Heights_EffectiveHS_TopDensityChartProof_jac_mul_jac_20a9522e716a
