-- Prove2me | Theorems.hex_54.hex_7d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_hypOne_rest_rest
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_rest_rest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:41:37.005342+00:00
-- url     : https://prove2.me/theorems/547dbdbf-7566-5ad5-8273-2fb8f7559d61
-- title:
--   Free: hyp One rest rest
-- statement:
--   The Free construction uses the hyp One rest rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HypOneZeroZero.lean#L25-L25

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.hypOne_rest_rest (i j : Fin M) : hypOne A i.succ.succ j.succ.succ = A i j := by sorry
