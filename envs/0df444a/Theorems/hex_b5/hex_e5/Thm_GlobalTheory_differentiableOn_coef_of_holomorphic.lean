-- Prove2me | Theorems.hex_b5.hex_e5.Thm_GlobalTheory_differentiableOn_coef_of_holomorphic
-- name    : GlobalTheory.differentiableOn_coef_of_holomorphic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:15.524605+00:00
-- url     : https://prove2.me/theorems/b5e5c3fd-17fa-4b6c-8bc3-e5bd1425ef58
-- title:
--   Global Theory: differentiable On coef of holomorphic
-- statement:
--   The Global Theory construction uses the differentiable On coef of holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientHolomorphicInBase.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientHolomorphicInBase.lean#L12-L38

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_45.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBase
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
open GlobalTheory
open Complex

theorem GlobalTheory.differentiableOn_coef_of_holomorphic :
    ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {U : Set E} (h : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ h (cov U g) →
      ∀ n : Fin g → ℤ, DifferentiableOn ℂ (coef h n) U := by sorry
