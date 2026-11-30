-- Prove2me | Theorems.hex_6e.hex_a9.Thm_GlobalTheory_T_hasSum_fourier_series_of_exp_decay
-- name    : GlobalTheory.T.hasSum_fourier_series_of_exp_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:34.513249+00:00
-- url     : https://prove2.me/theorems/6ea96cf1-912f-4a0c-8f8e-6b5a174b9c76
-- title:
--   T: has Sum fourier series of exp decay
-- statement:
--   The T construction uses the has Sum fourier series of exp decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumFourierSeriesOfExpDecayStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumFourierSeriesOfExpDecayStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ed.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecay
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasSum_fourier_series_of_exp_decay : ∀ {g : ℕ} (f : (Fin g → ℂ) → ℂ), Differentiable ℂ f → (∀ (j : Fin g) z, f (z + Pi.single j 1) = f z) → (∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n : Fin g → ℤ, ‖cf f n‖ ≤ M * Real.exp (-(2 * π * R) * l1 n)) → ∀ z : Fin g → ℂ, HasSum (fun n : Fin g → ℤ => cf f n * ex n z) (f z) := by sorry
