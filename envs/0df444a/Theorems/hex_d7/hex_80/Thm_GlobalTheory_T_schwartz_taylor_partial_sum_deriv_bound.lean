-- Prove2me | Theorems.hex_d7.hex_80.Thm_GlobalTheory_T_schwartz_taylor_partial_sum_deriv_bound
-- name    : GlobalTheory.T.schwartz_taylor_partial_sum_deriv_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:22.575848+00:00
-- url     : https://prove2.me/theorems/d7808fc3-caee-4dc9-9ed7-d6dd38dd6873
-- title:
--   T: schwartz taylor partial sum deriv bound
-- statement:
--   The T construction uses the schwartz taylor partial sum deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorPartialSumDerivBoundStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorPartialSumDerivBoundStatement.lean#L7-L11

import Mathlib
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBound
import Mathlib
import Definitions.hex_d2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_taylor_partial_sum_deriv_bound : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ (m a : ℕ) (x : V), ‖iteratedFDeriv ℝ a (fun y => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ ≤ |A| * |ρ| ^ a * Real.exp (|ρ| * ‖x‖) := by sorry
