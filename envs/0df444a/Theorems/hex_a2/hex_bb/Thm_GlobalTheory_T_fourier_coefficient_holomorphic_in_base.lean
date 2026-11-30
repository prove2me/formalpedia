-- Prove2me | Theorems.hex_a2.hex_bb.Thm_GlobalTheory_T_fourier_coefficient_holomorphic_in_base
-- name    : GlobalTheory.T.fourier_coefficient_holomorphic_in_base
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:27:02.92011+00:00
-- url     : https://prove2.me/theorems/a2bbb586-a656-42ef-b75c-cb8997f1211e
-- title:
--   T: fourier coefficient holomorphic in base
-- statement:
--   The T construction uses the fourier coefficient holomorphic in base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientHolomorphicInBaseStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientHolomorphicInBaseStatement.lean#L9-L10

import Mathlib
import Definitions.hex_45.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBase
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_64.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fourier_coefficient_holomorphic_in_base : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ h (cov U g) → ∀ n : Fin g → ℤ, DifferentiableOn ℂ (coef h n) U := by sorry
