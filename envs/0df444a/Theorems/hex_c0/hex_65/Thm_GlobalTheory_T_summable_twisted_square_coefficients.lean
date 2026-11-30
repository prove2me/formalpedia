-- Prove2me | Theorems.hex_c0.hex_65.Thm_GlobalTheory_T_summable_twisted_square_coefficients
-- name    : GlobalTheory.T.summable_twisted_square_coefficients
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:36:38.274125+00:00
-- url     : https://prove2.me/theorems/c0654eb9-19bd-45f8-8938-df0db40b174d
-- title:
--   T: summable twisted square coefficients
-- statement:
--   The T construction uses the summable twisted square coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableTwistedSquareCoefficientsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableTwistedSquareCoefficientsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_36.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableTwistedSquareCoefficients
import Mathlib
import Definitions.hex_ee.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableTwistedSquareCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_twisted_square_coefficients : ∀ (M N k : ℕ) [NeZero M] (hM : N ∣ M) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 1 ≤ k → (∀ n : ℕ, Nat.Coprime n N → ‖a (n ^ 2)‖ ≤ 2 * (n : ℝ) * (n : ℝ) ^ (k - 1)) → ∀ s : ℂ, 2 < s.re → LSeriesSummable (fun n : ℕ => DirichletCharacter.changeLevel hM χ⁻¹ (n : ZMod M) * a (n ^ 2)) (s + k - 1) := by sorry
