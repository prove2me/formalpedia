-- Prove2me | Theorems.hex_92.hex_ed.Thm_GroundTheory_Automorphic_FourierWhittaker_infiniteTrace_algebraMap_mul_ofCoord
-- name    : GroundTheory.Automorphic.FourierWhittaker.infiniteTrace_algebraMap_mul_ofCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:07:13.09001+00:00
-- url     : https://prove2.me/theorems/92edccc6-ba74-5f2b-b9ce-ed489d00d355
-- title:
--   Fourier Whittaker: infinite Trace algebra Map mul of Coord
-- statement:
--   The Fourier Whittaker construction uses the infinite Trace algebra Map mul of Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L67-L74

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

theorem GroundTheory.Automorphic.FourierWhittaker.infiniteTrace_algebraMap_mul_ofCoord (q : K) (t : BIdx K → ℝ) :
    GroundTheory.Global.infiniteTrace K (algebraMap K (InfiniteAdeleRing K) q * ofCoord t) =
      ∑ j, t j * (Algebra.trace ℚ K (q * integralBasis K j) : ℝ) := by sorry
