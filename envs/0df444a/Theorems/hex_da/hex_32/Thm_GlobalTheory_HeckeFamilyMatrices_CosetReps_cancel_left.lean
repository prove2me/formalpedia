-- Prove2me | Theorems.hex_da.hex_32.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_cancel_left
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.cancel_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:27.399132+00:00
-- url     : https://prove2.me/theorems/da32ce68-656d-55bf-9ab7-e2e6b8a909ba
-- title:
--   Coset Reps: cancel left
-- statement:
--   The Coset Reps construction uses the cancel left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L218-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L218-L220

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.cancel_left (g g' : SL(2, ℤ)) {X Y : Matrix (Fin 2) (Fin 2) ℤ} (h : mat g * X = mat g' * Y) :
    X = mat (g⁻¹ * g') * Y := by sorry
