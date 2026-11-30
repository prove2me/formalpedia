-- Prove2me | Theorems.hex_a6.hex_59.Thm_GlobalTheory_T_sum_lambda_pull_rho_identity
-- name    : GlobalTheory.T.sum_lambda_pull_rho_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:16:08.340391+00:00
-- url     : https://prove2.me/theorems/a659d900-322a-5729-b59a-0fe48b002e0c
-- title:
--   T: sum lambda pull rho identity
-- statement:
--   The T construction uses the sum lambda pull rho identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLambdaPullRhoIdentityStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLambdaPullRhoIdentityStatement.lean#L10-L11

import Mathlib
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_lambda_pull_rho_identity : ∀ {n g : ℕ} (a : Fin n → ℂ) (w : Ext (1 + 1 + g)), ∑ S : Finset (Fin (1 + 1)), lamL S (pullFullL a (rhoL (n := n) S w)) = w := by sorry
