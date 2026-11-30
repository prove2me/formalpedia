-- Prove2me | Theorems.hex_a3.hex_40.Thm_GroundTheory_Automorphic_FourierWhittaker_adelicChar_neg_pair_dualVec_torusPt
-- name    : GroundTheory.Automorphic.FourierWhittaker.adelicChar_neg_pair_dualVec_torusPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:07:13.064928+00:00
-- url     : https://prove2.me/theorems/a34058a3-1ffc-52d9-8571-39740167c482
-- title:
--   Fourier Whittaker: adelic Char neg pair dual Vec torus Pt
-- statement:
--   The Fourier Whittaker construction uses the adelic Char neg pair dual Vec torus Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L206-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L206-L220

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

theorem GroundTheory.Automorphic.FourierWhittaker.adelicChar_neg_pair_dualVec_torusPt (n : ι × BIdx K → ℤ) (t : ι × BIdx K → ℝ) :
    (GroundTheory.Global.adelicChar K (-pair (dualVec n) (torusPt t)) : ℂ) =
      UnitAddTorus.mFourier n (GroundTheory.Global.LatticePoisson.toTorus t) := by sorry
