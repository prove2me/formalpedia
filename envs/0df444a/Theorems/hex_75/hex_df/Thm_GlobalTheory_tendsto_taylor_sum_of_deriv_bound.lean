-- Prove2me | Theorems.hex_75.hex_df.Thm_GlobalTheory_tendsto_taylor_sum_of_deriv_bound
-- name    : GlobalTheory.tendsto_taylor_sum_of_deriv_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:04.957461+00:00
-- url     : https://prove2.me/theorems/75df3376-d367-44bf-8cf8-f6ddcab55ea0
-- title:
--   Global Theory: tendsto taylor sum of deriv bound
-- statement:
--   The Global Theory construction uses the tendsto taylor sum of deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorSeriesConverges.lean#L31-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTaylorSeriesConverges.lean#L31-L85

import Mathlib
import Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorSeriesConverges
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
open GlobalTheory

theorem GlobalTheory.tendsto_taylor_sum_of_deriv_bound : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ x : V, Tendsto (fun m : ℕ => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => x)) atTop (𝓝 (ψ x)) := by sorry
