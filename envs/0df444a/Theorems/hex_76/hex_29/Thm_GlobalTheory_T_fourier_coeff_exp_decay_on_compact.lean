-- Prove2me | Theorems.hex_76.hex_29.Thm_GlobalTheory_T_fourier_coeff_exp_decay_on_compact
-- name    : GlobalTheory.T.fourier_coeff_exp_decay_on_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:27:15.339934+00:00
-- url     : https://prove2.me/theorems/762960f2-2afc-4e9d-9c2e-744ed7b3016c
-- title:
--   T: fourier coeff exp decay on compact
-- statement:
--   The T construction uses the fourier coeff exp decay on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffExpDecayOnCompactStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffExpDecayOnCompactStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompact
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompactStatement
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

theorem GlobalTheory.T.fourier_coeff_exp_decay_on_compact : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} (a : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ a (cov U g) → (∀ j : Fin g, ∀ P ∈ cov U g, a (P.1, P.2 + Pi.single j 1) = a P) → ∀ K ⊆ U, IsCompact K → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n : Fin g → ℤ, ∀ b ∈ K, ‖cf (fun z => a (b, z)) n‖ ≤ M * Real.exp (-(2 * π * R) * l1 n) := by sorry
