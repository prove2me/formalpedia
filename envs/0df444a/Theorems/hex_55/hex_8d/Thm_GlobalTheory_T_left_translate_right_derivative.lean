-- Prove2me | Theorems.hex_55.hex_8d.Thm_GlobalTheory_T_left_translate_right_derivative
-- name    : GlobalTheory.T.left_translate_right_derivative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:42:31.310134+00:00
-- url     : https://prove2.me/theorems/558d25a0-e74c-53f1-b53e-ad562ee18b8e
-- title:
--   T: left translate right derivative
-- statement:
--   The T construction uses the left translate right derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateRightDerivativeStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateRightDerivativeStatement.lean#L11-L14

import Mathlib
import Definitions.hex_44.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivative
import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_a7.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.left_translate_right_derivative : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Mat n → V),
    ContDiffOn ℝ ∞ f (GLs n) → ∀ x ∈ GLs n, ContDiffOn ℝ ∞ (fun y => f (x * y)) (GLs n) ∧
      ∀ (w : List (Idx n)), ∀ y ∈ GLs n, Rw w (fun y => f (x * y)) y = Rw w f (x * y) := by sorry
