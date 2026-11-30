-- Prove2me | Theorems.hex_73.hex_ef.Thm_GlobalTheory_T_inverse_transform_locally_bounded
-- name    : GlobalTheory.T.inverse_transform_locally_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T20:46:40.144537+00:00
-- url     : https://prove2.me/theorems/73effd23-9286-42c7-8c04-453cd87d6f7c
-- title:
--   T: inverse transform locally bounded
-- statement:
--   The T construction uses the inverse transform locally bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseTransformLocallyBoundedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseTransformLocallyBoundedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fa.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseTransformLocallyBounded
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_ff.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussTubeOfTubeGood
import Definitions.hex_a9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseTransformLocallyBoundedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology PositivityTheory.RgEis GlobalTheory.CompanionTheory.TubeFourier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inverse_transform_locally_bounded : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (T : Type) [TopologicalSpace T] (φ : ℝ × ℝ → T → X), ExpDecay φ → (∀ g : T, Continuous fun t => φ t g) → ∀ C : Set (ℝ × ℝ), IsCompact C → ∀ g : T, ∃ U ∈ 𝓝 g, ∃ M : ℝ, ∀ l ∈ tube C, ∀ g' ∈ U, ‖inv (fun t => φ t g') l‖ ≤ M := by sorry
