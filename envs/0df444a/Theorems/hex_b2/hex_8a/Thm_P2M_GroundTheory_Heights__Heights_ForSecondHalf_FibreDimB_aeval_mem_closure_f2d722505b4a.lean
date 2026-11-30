-- Prove2me | Theorems.hex_b2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_aeval_mem_closure_f2d722505b4a
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_aeval_mem_closure_f2d722505b4a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:44:01.144352+00:00
-- url     : https://prove2.me/theorems/b28a01b6-a17f-590e-b3d3-66b460d9dd15
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B aeval mem closure f2d722505b4a: P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B aeval mem closure f2d722505b4a
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B aeval mem closure f2d722505b4a construction uses the P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B aeval mem closure f2d722505b4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L65-L70

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Definitions.hex_25.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PEvalKerKrullDim
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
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

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_aeval_mem_closure_f2d722505b4a {σ L : Type} [Field L] (y : σ → L) (f : MvPolynomial σ ℤ) :
    aeval y f ∈ Subfield.closure (Set.range y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«FibreDimB».«aeval_mem_closure» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_aeval_mem_closure_f2d722505b4a
