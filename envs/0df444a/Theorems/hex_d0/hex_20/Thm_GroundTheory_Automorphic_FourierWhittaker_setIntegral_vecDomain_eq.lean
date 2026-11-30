-- Prove2me | Theorems.hex_d0.hex_20.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_vecDomain_eq
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_vecDomain_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:07:15.299182+00:00
-- url     : https://prove2.me/theorems/d0207f14-0bab-569f-825c-46c11bc4b6e8
-- title:
--   Fourier Whittaker: set Integral vec Domain eq
-- statement:
--   The Fourier Whittaker construction uses the set Integral vec Domain eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L257-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L257-L307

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

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_vecDomain_eq {g : (ι → 𝔸[K]) → ℂ}
    (hg : ∀ x (z : ι → FiniteAdeleRing (𝓞 K) K),
      (∀ i, z i ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) →
        g (x + fun i => GroundTheory.Global.finiteAdeleInr (z i)) = g x) :
    ∫ x in vecDomain K ι, g x ∂vecMeasure K ι =
      ((Measure.pi fun _ : ι => GroundTheory.Global.finiteAdeleMeasure K) (finDomain K ι)).toReal *
        ∫ y in infDomain K ι, g (fun i => GroundTheory.Global.infiniteAdeleInl (y i))
          ∂Measure.pi fun _ : ι => GroundTheory.Global.infiniteAdeleMeasure K := by sorry
