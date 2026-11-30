-- Prove2me | Theorems.hex_b1.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_isFractionRing_c949fe48d386
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_isFractionRing_c949fe48d386
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:18:14.103951+00:00
-- url     : https://prove2.me/theorems/b1d560cb-b0e2-4b82-9170-0f2ef8ef2d05
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of is Fraction Ring c949fe48d386: P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of is Fraction Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of is Fraction Ring c949fe48d386 construction uses the P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of is Fraction Ring c949fe48d386 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L18-L25

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Definitions.hex_25.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PEvalKerKrullDim
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Theorems.hex_cd.hex_41.Thm_GroundTheory_Arith_Abelian_Jacobian_trdeg_eq_of_isFractionRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.ForSecondHalf.FibreDimB

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_isFractionRing_c949fe48d386 (B : Type) [CommRing B] [IsDomain B] (L : Type) [Field L] [Algebra B L]
    [IsFractionRing B L] (hB : Function.Injective (algebraMap ℤ B)) :
    Algebra.trdeg ℤ L = Algebra.trdeg ℤ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«FibreDimB».«trdeg_eq_of_isFractionRing» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_isFractionRing_c949fe48d386
