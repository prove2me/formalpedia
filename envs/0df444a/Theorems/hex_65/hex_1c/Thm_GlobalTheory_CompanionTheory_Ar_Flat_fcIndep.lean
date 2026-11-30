-- Prove2me | Theorems.hex_65.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcIndep
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.fcIndep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:28.24015+00:00
-- url     : https://prove2.me/theorems/651c630f-30b2-458c-b5ec-1ef4a337ef99
-- title:
--   Flat: fc Indep
-- statement:
--   The Flat construction uses the fc Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FcIndepDetNeZeroOfRank.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FcIndepDetNeZeroOfRank.lean#L15-L33

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.fcIndep : ∀ (p q : ℕ) (A : Matrix (Fin p) (Fin q ⊕ Fin p) ℂ) (Φ : Matrix (Fin q ⊕ Fin p) (Fin q) ℂ), A * Φ = 0 → A.rank = p → Φ.rank = q → (Φᴴ * Φ).det ≠ 0 ∧ (fromRows Φᴴ A).det ≠ 0 ∧ ∀ N : Matrix (Fin q) (Fin q ⊕ Fin p) ℂ, (fromRows N A).det * (Φᴴ * Φ).det = (fromRows Φᴴ A).det * (N * Φ).det := by sorry
