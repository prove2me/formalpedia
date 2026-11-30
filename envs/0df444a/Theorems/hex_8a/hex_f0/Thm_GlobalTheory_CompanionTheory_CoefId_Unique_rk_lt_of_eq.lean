-- Prove2me | Theorems.hex_8a.hex_f0.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_rk_lt_of_eq
-- name    : GlobalTheory.CompanionTheory.CoefId.Unique.rk_lt_of_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T17:45:36.720157+00:00
-- url     : https://prove2.me/theorems/8af07ec8-4633-5563-9787-6caf306fb146
-- title:
--   Unique: rk lt of eq
-- statement:
--   The Unique construction uses the rk lt of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L195-L199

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

theorem GlobalTheory.CompanionTheory.CoefId.Unique.rk_lt_of_eq {lev : Fin n → ℕ} {a b : Fin n} (hab : a < b) (h : lev a = lev b) :
    rk lev a < rk lev b := by sorry
