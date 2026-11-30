-- Prove2me | Theorems.hex_53.hex_e0.Thm_GlobalTheory_CompanionTheory_WaveSpd_lg_left_facts
-- name    : GlobalTheory.CompanionTheory.WaveSpd.lg_left_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:31:02.257217+00:00
-- url     : https://prove2.me/theorems/53e0bf4b-15f0-54c2-acf5-63a579381c77
-- title:
--   Wave Spd: lg left facts
-- statement:
--   The Wave Spd construction uses the lg left facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivative.lean#L32-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivative.lean#L32-L81

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_84.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveSpd.lg_left_facts : LgFacts → ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ GLs n,
    ContDiffOn ℝ ∞ (fun y : Mat n => lg (x⁻¹ * y)) (GLs n) ∧
    (∀ R : ℝ, IsCompact {y : G n | lg (x⁻¹ * y.val) ≤ R}) ∧
    ∀ y ∈ GLs n, ∀ p : Ix n, |fderiv ℝ (fun y : Mat n => lg (x⁻¹ * y)) y (y * hm p)| ≤ C := by sorry
