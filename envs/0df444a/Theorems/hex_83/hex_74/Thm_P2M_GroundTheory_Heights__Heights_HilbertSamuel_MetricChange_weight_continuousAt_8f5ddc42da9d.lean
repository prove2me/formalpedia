-- Prove2me | Theorems.hex_83.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_weight_continuousAt_8f5ddc42da9d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_weight_continuousAt_8f5ddc42da9d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:43.65873+00:00
-- url     : https://prove2.me/theorems/8374fe6a-b8d1-5193-9517-f659566a809c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change weight continuous At 8f5ddc42da9d: P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change weight continuous At 8f5ddc42da9d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change weight continuous At 8f5ddc42da9d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change weight continuous At 8f5ddc42da9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L19-L31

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_weight_continuousAt_8f5ddc42da9d (W : Weight L) (j : Fin A.n) {x : X} (hx : x ∈ (A.chart j).source) :
    ContinuousAt (W.φ j) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MetricChange».«weight_continuousAt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_weight_continuousAt_8f5ddc42da9d
