-- Prove2me | Theorems.hex_6b.hex_15.Thm_GlobalTheory_SiegQ_good_unitPart
-- name    : GlobalTheory.SiegQ.good_unitPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:41:43.634788+00:00
-- url     : https://prove2.me/theorems/6b153937-d134-4a34-8ae0-d2317131b434
-- title:
--   Sieg Q: good unit Part
-- statement:
--   The Sieg Q construction uses the good unit Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L601-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L601-L668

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
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}

theorem GlobalTheory.SiegQ.good_unitPart {c M a : ℕ} (hc : 0 < c) (hM : 0 < M)
    (ha : a < M) {v : ℂ} (hv : ‖v‖ = 1)
    (h1 : v ∈ R) (h2 : v⁻¹ ∈ R) (h3 : a = 0 → (1 - v) ^ (c ^ 2) * (1 - v ^ c)⁻¹ ∈ R)
    (h4 : 0 < a → M ∣ c * a → v ^ c ≠ 1 ∧ (1 - v ^ c)⁻¹ ∈ R) :
    _root_.GlobalTheory.SiegQ.Good R (_root_.GlobalTheory.SiegQ.unitPart c M a v) := by sorry
