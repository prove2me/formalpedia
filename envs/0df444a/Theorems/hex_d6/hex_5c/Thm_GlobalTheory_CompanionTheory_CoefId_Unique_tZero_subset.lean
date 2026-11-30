-- Prove2me | Theorems.hex_d6.hex_5c.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_subset
-- name    : GlobalTheory.CompanionTheory.CoefId.Unique.tZero_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:36.806347+00:00
-- url     : https://prove2.me/theorems/d65c597d-5ec1-5ae6-8731-05026f7b3129
-- title:
--   Unique: t Zero subset
-- statement:
--   The Unique construction uses the t Zero subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L42-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L42-L42

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CoefId.Unique.tZero_subset (lev : Fin n → ℕ) : tZero lev ⊆ prs n := by sorry
