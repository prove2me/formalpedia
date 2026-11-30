-- Prove2me | Theorems.hex_c7.hex_70.Thm_ModelDimension_Alg_dense_algebraic
-- name    : ModelDimension.Alg.dense_algebraic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:05.330461+00:00
-- url     : https://prove2.me/theorems/c7701a7f-a18f-448b-8b5d-daeb9921a867
-- title:
--   Alg: dense algebraic
-- statement:
--   The Alg construction uses the dense algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean#L55-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EventuallyRoot.lean#L55-L124

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]

theorem ModelDimension.Alg.dense_algebraic [CharZero K] (hH : HenselN K) (hZ : ∀ z : ℤ, ‖(z : K)‖ ≤ 1) (N : ℕ) (hN0 : N ≠ 0)
    (hN : ‖(N : K)‖ < 1)
    (hC : ∀ α : K, ‖α‖ ≤ 1 → ∃ m : ℕ, ∀ δ > 0, ∃ P : ℤ[X], P.Monic ∧ P.natDegree = m ∧ ‖aeval α P‖ < δ) :
    Dense {x : K | IsAlgebraic ℤ x} := by sorry
