-- Prove2me | Theorems.hex_ca.hex_1c.Thm_GroundTheory_Automorphic_Sobolev_opBound_smulLeft_fourierMultiplier
-- name    : GroundTheory.Automorphic.Sobolev.opBound_smulLeft_fourierMultiplier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:20:14.994974+00:00
-- url     : https://prove2.me/theorems/ca1c7a73-d6b5-4be1-b4e8-82cd88b2cfa1
-- title:
--   Sobolev: op Bound smul Left fourier Multiplier
-- statement:
--   The Sobolev construction uses the op Bound smul Left fourier Multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L257-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L257-L269

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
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

theorem GroundTheory.Automorphic.Sobolev.opBound_smulLeft_fourierMultiplier (χ : 𝓢(E, ℂ)) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (t : ℝ) (hA : MemLp (weight t : E → ℂ) 2 volume)
    (hB : MemLp (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume) :
    OpBound (smulLeftCLM ℂ (χ : E → ℂ) ∘L fourierMultiplierCLM ℂ g) t t
      ((∫ x, ‖χ x‖) * (eLpNorm (weight t : E → ℂ) 2 volume).toReal *
        (eLpNorm (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume).toReal) := by sorry
