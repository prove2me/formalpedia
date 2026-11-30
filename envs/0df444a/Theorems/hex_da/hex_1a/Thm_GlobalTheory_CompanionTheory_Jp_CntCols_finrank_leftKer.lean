-- Prove2me | Theorems.hex_da.hex_1a.Thm_GlobalTheory_CompanionTheory_Jp_CntCols_finrank_leftKer
-- name    : GlobalTheory.CompanionTheory.Jp.CntCols.finrank_leftKer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:40.620244+00:00
-- url     : https://prove2.me/theorems/da1a010c-242d-5d1c-960a-41d3762eb64d
-- title:
--   Cnt Cols: finrank left Ker
-- statement:
--   The Cnt Cols construction uses the finrank left Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRank.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRank.lean#L35-L41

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

theorem GlobalTheory.CompanionTheory.Jp.CntCols.finrank_leftKer {n : ℕ} (D : Matrix (Fin n) (Fin n) k) :
    Module.finrank k (LinearMap.ker Dᵀ.mulVecLin) = n - D.rank := by sorry
