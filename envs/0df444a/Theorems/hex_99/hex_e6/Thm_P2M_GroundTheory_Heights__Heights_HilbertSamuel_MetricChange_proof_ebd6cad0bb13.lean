-- Prove2me | Theorems.hex_99.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_proof_ebd6cad0bb13
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_proof_ebd6cad0bb13
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:43.192517+00:00
-- url     : https://prove2.me/theorems/99e60cd9-fe98-514e-a3c4-16f28d2b543d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change proof ebd6cad0bb13: P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change proof ebd6cad0bb13
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change proof ebd6cad0bb13 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Change proof ebd6cad0bb13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L87-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricChange.lean#L87-L211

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_proof_ebd6cad0bb13 (hG : GramChiDerivative.Statement) (hBI : BergmanIntegrable.Statement)
    (hBD : BergmanDensIntegrable.Statement) (hU : UniformBergmanBound.Statement)
    (hL : BergmanL1Convergence.Statement) : MetricChange.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MetricChange».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricChange_proof_ebd6cad0bb13
