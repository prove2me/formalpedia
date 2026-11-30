-- Prove2me | Theorems.hex_99.hex_c2.Thm_GlobalTheory_HeckeFamilyMatrices_Decay_per_exists
-- name    : GlobalTheory.HeckeFamilyMatrices.Decay.per_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:11.672999+00:00
-- url     : https://prove2.me/theorems/99c24d61-3c7b-5d70-9b87-e810ce418f18
-- title:
--   Decay: per exists
-- statement:
--   The Decay construction uses the per exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DecayAtCusp.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DecayAtCusp.lean#L17-L23

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEvalSmulMulImRpowPolyDegreeSlashStatement
import Definitions.hex_c2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormSlashHoloDecayStatement
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodPolynomialLimitAtCuspStatement
import Definitions.hex_dd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LimitPolyOfPeriodicSlashFamilyConstStatement
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMulStatement
import Definitions.hex_6d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpowStatement
import Definitions.hex_dc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecayAtCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Decay

theorem GlobalTheory.HeckeFamilyMatrices.Decay.per_exists : ∀ (Γ : Subgroup SL(2, ℤ)), Γ.FiniteIndex → ∀ σ : SL(2, ℤ), ∃ n : ℕ, 0 < n ∧ σ * ModularGroup.T ^ (n : ℤ) * σ⁻¹ ∈ Γ := by sorry
