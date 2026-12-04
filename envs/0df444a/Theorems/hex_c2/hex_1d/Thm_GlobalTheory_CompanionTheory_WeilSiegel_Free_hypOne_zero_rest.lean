-- Prove2me | Theorems.hex_c2.hex_1d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_hypOne_zero_rest
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_zero_rest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:42:01.220995+00:00
-- url     : https://prove2.me/theorems/c21dd635-bd74-5204-ab15-2ed5ded36aad
-- title:
--   Free: hyp One zero rest
-- statement:
--   The Free construction uses the hyp One zero rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L21-L21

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_zero_rest (j : Fin M) : hypOne A 0 j.succ.succ = 0 := by sorry
