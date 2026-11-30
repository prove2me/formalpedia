-- Prove2me | Theorems.hex_61.hex_f3.Thm_GroundTheory_Automorphic_FourierWhittaker_measure_finDomain_mul_measure_infDomain
-- name    : GroundTheory.Automorphic.FourierWhittaker.measure_finDomain_mul_measure_infDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:07:14.89916+00:00
-- url     : https://prove2.me/theorems/61f3ba7b-225a-5583-81dc-3d31ce0b8ce7
-- title:
--   Fourier Whittaker: measure fin Domain mul measure inf Domain
-- statement:
--   The Fourier Whittaker construction uses the measure fin Domain mul measure inf Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L384-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L384-L395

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

theorem GroundTheory.Automorphic.FourierWhittaker.measure_finDomain_mul_measure_infDomain :
    ((Measure.pi fun _ : ι => GroundTheory.Global.finiteAdeleMeasure K) (finDomain K ι)).toReal *
      ((Measure.pi fun _ : ι => GroundTheory.Global.infiniteAdeleMeasure K) (infDomain K ι)).toReal = 1 := by sorry
