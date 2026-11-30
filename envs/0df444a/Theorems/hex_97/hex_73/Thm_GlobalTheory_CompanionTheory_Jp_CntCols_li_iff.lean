-- Prove2me | Theorems.hex_97.hex_73.Thm_GlobalTheory_CompanionTheory_Jp_CntCols_li_iff
-- name    : GlobalTheory.CompanionTheory.Jp.CntCols.li_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:40.247986+00:00
-- url     : https://prove2.me/theorems/97737dcc-3f29-5618-93f4-fd35b649f5f5
-- title:
--   Cnt Cols: li iff
-- statement:
--   The Cnt Cols construction uses the li iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRank.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardCompletionsToFullRank.lean#L43-L57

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

theorem GlobalTheory.CompanionTheory.Jp.CntCols.li_iff {V Z ι : Type} [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z] [Fintype ι]
    (b : Module.Basis ι k Z) (g : Z →ₗ[k] V) :
    LinearIndependent k (fun i => g (b i)) ↔ ∀ y, g y = 0 → y = 0 := by sorry
