-- Prove2me | Theorems.hex_a9.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_lerp_isSemipositive_56d1af79d6e7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_lerp_isSemipositive_56d1af79d6e7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:46.158695+00:00
-- url     : https://prove2.me/theorems/a938ef08-d7cd-5c8a-aa05-59c1c8254ecb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change lerp is Semipositive 56d1af79d6e7: P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change lerp is Semipositive 56d1af79d6e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change lerp is Semipositive 56d1af79d6e7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change lerp is Semipositive 56d1af79d6e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L66-L85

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_lerp_isSemipositive_56d1af79d6e7 {W₀ W₁ : Weight L} (h₀ : W₀.IsSemipositive) (h₁ : W₁.IsSemipositive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (W₀.lerp W₁ t).IsSemipositive := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MetricChange».«lerp_isSemipositive» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_lerp_isSemipositive_56d1af79d6e7
