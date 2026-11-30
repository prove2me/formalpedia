-- Prove2me | Theorems.hex_5f.hex_c6.Thm_GroundTheory_Automorphic_FourierWhittaker_IsIntegralPeriodic_integrand_finite
-- name    : GroundTheory.Automorphic.FourierWhittaker.IsIntegralPeriodic.integrand_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:07:15.448656+00:00
-- url     : https://prove2.me/theorems/5fc605c0-f8db-55c9-bafd-c7c60b644f0f
-- title:
--   Is Integral Periodic: integrand finite
-- statement:
--   The Is Integral Periodic construction uses the integrand finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L222-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L222-L235

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.IsIntegralPeriodic.integrand_finite {f : (ι → 𝔸[K]) → ℂ} (hf : IsIntegralPeriodic f)
    {ξ : ι → K} (hξ : IsDual ξ) (x : ι → 𝔸[K]) {z : ι → FiniteAdeleRing (𝓞 K) K}
    (hz : ∀ i, z i ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) :
    f (x + fun i => GroundTheory.Global.finiteAdeleInr (z i)) *
        (GroundTheory.Global.adelicChar K (-pair ξ (x + fun i => GroundTheory.Global.finiteAdeleInr (z i))) : ℂ) =
      f x * (GroundTheory.Global.adelicChar K (-pair ξ x) : ℂ) := by sorry
