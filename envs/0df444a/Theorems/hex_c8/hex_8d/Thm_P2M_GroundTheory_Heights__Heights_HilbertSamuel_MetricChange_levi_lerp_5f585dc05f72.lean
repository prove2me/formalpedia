-- Prove2me | Theorems.hex_c8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_levi_lerp_5f585dc05f72
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_levi_lerp_5f585dc05f72
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:20.503631+00:00
-- url     : https://prove2.me/theorems/c88d7982-2f90-5982-93cd-cc69415a46da
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change levi lerp 5f585dc05f72: P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change levi lerp 5f585dc05f72
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change levi lerp 5f585dc05f72 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change levi lerp 5f585dc05f72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L41-L64

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MetricChange
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_levi_lerp_5f585dc05f72 {ι : Type*} [Fintype ι] {f₀ f₁ : (ι → ℂ) → ℝ} {y : ι → ℂ}
    (h₀ : ContDiffAt ℝ 2 f₀ y) (h₁ : ContDiffAt ℝ 2 f₁ y) (t : ℝ) (w : ι → ℂ) :
    levi (fun z ↦ f₀ z + t * (f₁ z - f₀ z)) y w = (1 - t) * levi f₀ y w + t * levi f₁ y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MetricChange».«levi_lerp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_levi_lerp_5f585dc05f72
