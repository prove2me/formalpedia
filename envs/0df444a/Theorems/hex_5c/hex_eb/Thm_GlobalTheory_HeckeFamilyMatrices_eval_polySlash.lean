-- Prove2me | Theorems.hex_5c.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_eval_polySlash
-- name    : GlobalTheory.HeckeFamilyMatrices.eval_polySlash
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:28.39113+00:00
-- url     : https://prove2.me/theorems/5ceb91dc-0aea-45a6-8b51-59c92bcde9cd
-- title:
--   Hecke Family Matrices: eval poly Slash
-- statement:
--   The Hecke Family Matrices construction uses the eval poly Slash property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalPolyDegreeSlashAction.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalPolyDegreeSlashAction.lean#L8-L27

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.eval_polySlash : ∀ (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) (z : ℂ), p ∈ degreeLT ℂ (w + 1) → ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ≠ 0 → (slP w g p).eval z = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ w * p.eval (((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))) := by sorry
