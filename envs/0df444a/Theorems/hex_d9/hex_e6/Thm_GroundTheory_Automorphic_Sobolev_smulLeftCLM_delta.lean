-- Prove2me | Theorems.hex_d9.hex_e6.Thm_GroundTheory_Automorphic_Sobolev_smulLeftCLM_delta
-- name    : GroundTheory.Automorphic.Sobolev.smulLeftCLM_delta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:08.498962+00:00
-- url     : https://prove2.me/theorems/d9e61efe-22a7-4709-88a0-bf009070e056
-- title:
--   Sobolev: smul Left CLM delta
-- statement:
--   The Sobolev construction uses the smul Left CLM delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean#L18-L23

import Mathlib
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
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

theorem GroundTheory.Automorphic.Sobolev.smulLeftCLM_delta (θ : 𝓢(E, ℂ)) (x₀ : E) :
    smulLeftCLM ℂ (θ : E → ℂ) (TemperedDistribution.delta x₀ : 𝓢'(E, ℂ)) =
      θ x₀ • (TemperedDistribution.delta x₀ : 𝓢'(E, ℂ)) := by sorry
