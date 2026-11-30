-- Prove2me | Theorems.hex_b4.hex_8d.Thm_GlobalTheory_CompanionTheory_Jp_CntCols_rank_fromCols_eq_iff
-- name    : GlobalTheory.CompanionTheory.Jp.CntCols.rank_fromCols_eq_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:40.619993+00:00
-- url     : https://prove2.me/theorems/b48d2891-78c0-55e4-bf00-51895edf91c1
-- title:
--   Cnt Cols: rank from Cols eq iff
-- statement:
--   The Cnt Cols construction uses the rank from Cols eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRank.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRank.lean#L9-L33

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_f7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CntCols
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.Jp.CntCols.rank_fromCols_eq_iff {n : ℕ} (C D : Matrix (Fin n) (Fin n) k) :
    (Matrix.fromCols C D).rank = n ↔ ∀ y : Fin n → k, y ᵥ* C = 0 → y ᵥ* D = 0 → y = 0 := by sorry
