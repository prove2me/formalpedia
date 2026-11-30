-- Prove2me | Theorems.hex_77.hex_3e.Thm_GlobalTheory_TailBound_sum_tsum_abs_le
-- name    : GlobalTheory.TailBound.sum_tsum_abs_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:09:32.027315+00:00
-- url     : https://prove2.me/theorems/773e11bc-1ea0-5c65-9e20-11110fdf292c
-- title:
--   Tail Bound: sum tsum abs le
-- statement:
--   The Tail Bound construction uses the sum tsum abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean#L28-L59

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound

theorem GlobalTheory.TailBound.sum_tsum_abs_le (p b c : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ b) (hbp : b ≤ p / 2) (hc : 0 ≤ c) (N : ℕ)
    (F : ℕ → ℕ → ℝ)
    (hF : ∀ k ∈ Icc 2 N, ∀ n, |F k n| ≤ (p ^ k)⁻¹ ^ (n + 1) * (c * b ^ (k - 1))) :
    ∑ k ∈ Icc 2 N, ∑' n, |F k n| ≤ 4 * c * b / p ^ 2 := by sorry
