-- Prove2me | Theorems.hex_80.hex_7f.Thm_GlobalTheory_T_pAdicCompletionLaurent_eq_sum_pthPowers_mod_p
-- name    : GlobalTheory.T.pAdicCompletionLaurent_eq_sum_pthPowers_mod_p
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:44:58.208469+00:00
-- url     : https://prove2.me/theorems/807fd909-977a-5911-96d6-cb4e7a50cca4
-- title:
--   T: p Adic Completion Laurent eq sum pth Powers mod p
-- statement:
--   The T construction uses the p Adic Completion Laurent eq sum pth Powers mod p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PAdicCompletionLaurentEqSumPthPowersModPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PAdicCompletionLaurentEqSumPthPowersModPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModP
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_68.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pAdicCompletionLaurent_eq_sum_pthPowers_mod_p : ∀ (p : ℕ) [Fact p.Prime] (x : O0 p), ∃ (g : Fin p → O0 p) (h : O0 p), x = ∑ j : Fin p, qO p ^ (j : ℕ) * g j ^ p + (p : O0 p) * h := by sorry
