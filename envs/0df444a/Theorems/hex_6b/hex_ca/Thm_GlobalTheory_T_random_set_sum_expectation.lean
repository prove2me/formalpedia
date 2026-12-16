-- Prove2me | Theorems.hex_6b.hex_ca.Thm_GlobalTheory_T_random_set_sum_expectation
-- name    : GlobalTheory.T.random_set_sum_expectation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:09:29.42524+00:00
-- url     : https://prove2.me/theorems/6bca48c8-cc23-5f9b-a9f7-1a2f65262a19
-- title:
--   T: random set sum expectation
-- statement:
--   The T construction uses the random set sum expectation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectationStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectationStatement.lean#L9-L14

import Mathlib
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.random_set_sum_expectation : ∀ {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) (ν : Measure Y)
  (L : Ω → Set Y) (φ : Y → ℝ≥0∞) (c : ℝ≥0∞), Measurable φ →
  (∀ s : ℝ≥0∞, Measurable fun ω => (((L ω ∩ {y | s < φ y}).encard : ℕ∞) : ℝ≥0∞)) →
  (∀ s : ℝ≥0∞, ∫⁻ ω, (((L ω ∩ {y | s < φ y}).encard : ℕ∞) : ℝ≥0∞) ∂P = c * ν {y | s < φ y}) →
    Measurable (fun ω => ∑' y : L ω, φ y) ∧ ∫⁻ ω, ∑' y : L ω, φ y ∂P = c * ∫⁻ y, φ y ∂ν := by sorry
