-- Prove2me | Theorems.hex_8f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_gen_73b4ff196423
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_gen_73b4ff196423
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:34:24.818915+00:00
-- url     : https://prove2.me/theorems/8fe45073-6c8e-4330-a717-b8df8b8fb717
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of gen 73b4ff196423: P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of gen 73b4ff196423
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of gen 73b4ff196423 construction uses the P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg eq of gen 73b4ff196423 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L27-L46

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

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_gen_73b4ff196423 {σ L : Type} [Field L] (y : σ → L) (P : Ideal (MvPolynomial σ ℤ))
    (hker : RingHom.ker (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] L) = P)
    (hZ : Function.Injective (algebraMap ℤ L))
    (hgen : ∀ z : L, ∃ f g : MvPolynomial σ ℤ, z = aeval y f / aeval y g) :
    Algebra.trdeg ℤ L = Algebra.trdeg ℤ (MvPolynomial σ ℤ ⧸ P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«FibreDimB».«trdeg_eq_of_gen» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_eq_of_gen_73b4ff196423
