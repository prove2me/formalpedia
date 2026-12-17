-- Prove2me | Theorems.hex_74.hex_6c.Thm_GlobalTheory_T_complete_symmetric_mul_difference
-- name    : GlobalTheory.T.complete_symmetric_mul_difference
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:58:53.575644+00:00
-- url     : https://prove2.me/theorems/746ce148-8490-540e-81c6-9942f8e9ced8
-- title:
--   T: complete symmetric mul difference
-- statement:
--   The T construction uses the complete symmetric mul difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteSymmetricMulDifferenceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteSymmetricMulDifferenceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_af.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifference
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.LineForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complete_symmetric_mul_difference : ∀ k : ℕ, aeval ![X 0 + X 1, X 0 * X 1] (hs k) * (X 0 - X 1) = (X 0 ^ (k + 1) - X 1 ^ (k + 1) : MvPolynomial (Fin 2) ℝ) := by sorry
