-- Prove2me | Theorems.hex_c3.hex_b8.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_hypOne_one_rest
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_one_rest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:41:30.386214+00:00
-- url     : https://prove2.me/theorems/c3b8eb7b-a564-503a-9178-3fd63619cb61
-- title:
--   Free: hyp One one rest
-- statement:
--   The Free construction uses the hyp One one rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L22-L22

import Mathlib
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMMemFramesEIff
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {K : Type} [Zero K] [One K] {M : ℕ} (A : Matrix (Fin M) (Fin M) K)

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_one_rest (j : Fin M) : hypOne A 1 j.succ.succ = 0 := by sorry
