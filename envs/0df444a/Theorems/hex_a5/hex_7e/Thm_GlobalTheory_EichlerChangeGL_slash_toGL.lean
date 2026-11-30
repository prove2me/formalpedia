-- Prove2me | Theorems.hex_a5.hex_7e.Thm_GlobalTheory_EichlerChangeGL_slash_toGL
-- name    : GlobalTheory.EichlerChangeGL.slash_toGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:16:20.996474+00:00
-- url     : https://prove2.me/theorems/a57ed004-d01a-5d50-a831-1c6a0ea2faba
-- title:
--   Eichler Change GL: slash to GL
-- statement:
--   The Eichler Change GL construction uses the slash to GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralChangeOfVariablesIntMatrixSlash.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralChangeOfVariablesIntMatrixSlash.lean#L38-L43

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

theorem GlobalTheory.EichlerChangeGL.slash_toGL (k : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ) (h : 0 < g.det) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] toGL g) τ = f (toGL g • τ) * ((g.det : ℤ) : ℂ) ^ (k - 1) *
      (((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ)) ^ (-k) := by sorry
