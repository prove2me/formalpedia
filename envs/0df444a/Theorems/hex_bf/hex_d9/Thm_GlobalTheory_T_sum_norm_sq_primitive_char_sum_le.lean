-- Prove2me | Theorems.hex_bf.hex_d9.Thm_GlobalTheory_T_sum_norm_sq_primitive_char_sum_le
-- name    : GlobalTheory.T.sum_norm_sq_primitive_char_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:16.457982+00:00
-- url     : https://prove2.me/theorems/bfd95a7b-50ab-588a-9fea-e2a27e267cf9
-- title:
--   T: sum norm sq primitive char sum le
-- statement:
--   The T construction uses the sum norm sq primitive char sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultiplicativeLargeSieveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultiplicativeLargeSieveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieve
import Mathlib
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_norm_sq_primitive_char_sum_le : ∀ (Q M N : ℕ) (a : ℕ → ℂ), 1 ≤ Q → ∑ q ∈ Finset.range Q, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive}, ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ (n : ZMod (q + 1))‖ ^ 2 ≤ ((Q : ℝ) ^ 2 + 2 * Real.pi * N) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by sorry
