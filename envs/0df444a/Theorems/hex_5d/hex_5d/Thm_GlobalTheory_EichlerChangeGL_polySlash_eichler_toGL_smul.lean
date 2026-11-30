-- Prove2me | Theorems.hex_5d.hex_5d.Thm_GlobalTheory_EichlerChangeGL_polySlash_eichler_toGL_smul
-- name    : GlobalTheory.EichlerChangeGL.polySlash_eichler_toGL_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:16:21.518169+00:00
-- url     : https://prove2.me/theorems/5d5dcec0-363b-567d-981c-7ab9f7431ba2
-- title:
--   Eichler Change GL: poly Slash eichler to GL smul
-- statement:
--   The Eichler Change GL construction uses the poly Slash eichler to GL smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralChangeOfVariablesIntMatrixSlash.lean#L48-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralChangeOfVariablesIntMatrixSlash.lean#L48-L131

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_07.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariables
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlash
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
noncomputable section
open GlobalTheory GlobalTheory.EichlerChangeGL
open GlobalTheory.EichlerChange

theorem GlobalTheory.EichlerChangeGL.polySlash_eichler_toGL_smul : ∀ (k : ℕ), 2 ≤ k → ∀ (f : ℍ → ℂ), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f →
    ∀ (β : Matrix (Fin 2) (Fin 2) ℤ), 0 < β.det → ∀ τ : ℍ,
      slP (k - 2) β (eichler (k - 2) f (toGL β • τ)) = eichler (k - 2) (f ∣[(k : ℤ)] toGL β) τ +
        slP (k - 2) β (eichler (k - 2) f (toGL β • UpperHalfPlane.I)) := by sorry
