-- Prove2me | Theorems.hex_c6.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjContract_imageVar_eq_6005c2a2e946
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ProjContract_imageVar_eq_6005c2a2e946
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:07:00.450881+00:00
-- url     : https://prove2.me/theorems/c62fa4f9-afff-41d7-a8f4-74b9b088b7c2
-- title:
--   P2 M Ground Theory Heights  Heights Targets Proj Contract image Var eq 6005c2a2e946: P2 M Ground Theory Heights  Heights Targets Proj Contract image Var eq 6005c2a2e946
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Proj Contract image Var eq 6005c2a2e946 construction uses the P2 M Ground Theory Heights  Heights Targets Proj Contract image Var eq 6005c2a2e946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/ProjContract.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/ProjContract.lean#L94-L101

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_2d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntNumPoint
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_af.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_BlockInclInjectiveOfEmbedding
import Definitions.hex_e1.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Targets.ProjContract
variable {F : Type u} [Field F] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}

theorem P2M_GroundTheory_Heights__Heights_Targets_ProjContract_imageVar_eq_6005c2a2e946 (hv : AI.I1.IsBlockMap κ v) (V' : Ideal (Geo.MRingOver F ι')) :
    AI.I1.imageVar F v V' = (FieldNumbers.contractPrime (emb hv) V').comap
      (rename (blockEquiv hv) : Geo.MRingOver F ι →ₐ[F] _).toRingHom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ProjContract».«imageVar_eq» := P2M_GroundTheory_Heights__Heights_Targets_ProjContract_imageVar_eq_6005c2a2e946
