-- Prove2me | Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg
-- name    : GroundTheory.Automorphic.Sobolev.HasOrder.neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T01:59:11.685556+00:00
-- url     : https://prove2.me/theorems/4b02e67d-bfbf-568a-b40f-13465c4e08e1
-- title:
--   Has Order: neg
-- statement:
--   The Has Order construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticOperators.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticOperators.lean#L53-L54

import Mathlib
import Definitions.hex_94.hex_15.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevMultiplication
import Definitions.hex_0e.hex_02.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
open GroundTheory.Automorphic.Sobolev.HasOrder
variable {T T₁ T₂ : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {k k₁ k₂ : ℝ}

theorem GroundTheory.Automorphic.Sobolev.HasOrder.neg (h : HasOrder T k) : HasOrder (-T) k := by sorry
