-- Prove2me | Theorems.hex_cf.hex_df.Thm_GlobalTheory_T_analytic_group_law_bounded_commutator
-- name    : GlobalTheory.T.analytic_group_law_bounded_commutator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:11:10.146983+00:00
-- url     : https://prove2.me/theorems/cfdf9029-d72b-4829-9dee-5d4b69d10ebd
-- title:
--   T: analytic group law bounded commutator
-- statement:
--   The T construction uses the analytic group law bounded commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticGroupLawBoundedCommutatorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AnalyticGroupLawBoundedCommutatorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_44.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticGroupLawBoundedCommutator
import Mathlib
import Definitions.hex_e8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticGroupLawBoundedCommutatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.analytic_group_law_bounded_commutator : ∀ {B V W : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (b₀ : B) (G : B × V × V → W) (R : ℝ), 0 < R → DifferentiableOn ℂ G (ball b₀ R ×ˢ ball (0 : V) R ×ˢ ball (0 : V) R) → (∀ p ∈ ball b₀ R ×ˢ ball (0 : V) R ×ˢ ball (0 : V) R, ‖G p‖ ≤ 1) → (∀ b ∈ ball b₀ R, ∀ s ∈ ball (0 : V) R, G (b, s, 0) = 0 ∧ G (b, 0, s) = 0) → ∀ b ∈ ball b₀ R, ∀ s ∈ ball (0 : V) R, ∀ t ∈ ball (0 : V) R, ‖G (b, s, t)‖ ≤ ‖s‖ * ‖t‖ / R ^ 2 := by sorry
