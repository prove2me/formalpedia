-- Prove2me | Theorems.hex_9f.hex_cf.Thm_GlobalTheory_SiegQ_hasQ_tc
-- name    : GlobalTheory.SiegQ.hasQ_tc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:44.277875+00:00
-- url     : https://prove2.me/theorems/9fcf8f41-6f55-4303-93e6-03b5632bc2ca
-- title:
--   Sieg Q: has Q tc
-- statement:
--   The Sieg Q construction uses the has Q tc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L40-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L40-L59

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter

theorem GlobalTheory.SiegQ.hasQ_tc {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {M : ℕ} (hM : 0 < M) :
    _root_.GlobalTheory.QFam.HasQ M (fun τ => F (_root_.GlobalTheory.SiegQ.qv M τ)) (_root_.GlobalTheory.SiegQ.tc F) := by sorry
