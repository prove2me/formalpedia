-- Prove2me | Theorems.hex_6b.hex_f1.Thm_GlobalTheory_T_dense_analytic_growth_schwartz
-- name    : GlobalTheory.T.dense_analytic_growth_schwartz
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:20.333603+00:00
-- url     : https://prove2.me/theorems/6bf1942d-7a0c-5db7-97dc-c8dc4710255f
-- title:
--   T: dense analytic growth schwartz
-- statement:
--   The T construction uses the dense analytic growth schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseAnalyticGrowthSchwartzStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseAnalyticGrowthSchwartzStatement.lean#L6-L10

import Mathlib
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartz
import Mathlib
import Definitions.hex_47.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dense_analytic_growth_schwartz : (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
      Dense {φ : SchwartzMap W ℂ | HasCompactSupport (⇑φ)}) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    Dense {ψ : SchwartzMap V ℂ | ∃ A ρ : ℝ, ∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j} := by sorry
