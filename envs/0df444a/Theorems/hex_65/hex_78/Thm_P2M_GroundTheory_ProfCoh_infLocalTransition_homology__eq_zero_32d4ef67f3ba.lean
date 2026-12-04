-- Prove2me | Theorems.hex_65.hex_78.Thm_P2M_GroundTheory_ProfCoh_infLocalTransition_homology__eq_zero_32d4ef67f3ba
-- name    : P2M_GroundTheory_ProfCoh_infLocalTransition_homology__eq_zero_32d4ef67f3ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:11.377191+00:00
-- url     : https://prove2.me/theorems/6578f681-b2ad-5d7c-87ad-fa2a0db48733
-- title:
--   P2 M Ground Theory Prof Coh inf Local Transition homology  eq zero 32d4ef67f3ba: P2 M Ground Theory Prof Coh inf Local Transition homology  eq zero 32d4ef67f3ba
-- statement:
--   The P2 M Ground Theory Prof Coh inf Local Transition homology  eq zero 32d4ef67f3ba construction uses the P2 M Ground Theory Prof Coh inf Local Transition homology  eq zero 32d4ef67f3ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L195-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L195-L213

import Mathlib
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable {F M E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ M)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [Fact (M ≤ E)] [F.1.fixingSubgroup.Normal] [M.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
set_option maxHeartbeats 4000000

theorem P2M_GroundTheory_ProfCoh_infLocalTransition_homology__eq_zero_32d4ef67f3ba (n : ℕ) (w : (cochainsComplex (infLocalLevelRep ι F)).cycles n)
    (u' : (cochainsComplex (infLocalLevelRep ι M)).X ((ComplexShape.up ℕ).prev n))
    (hu : ((cochainsComplex (galUnitsZ v.Completion (AlgebraicClosure v.Completion))).d _ n).hom (((infLocalCochainsInfl ι M).f _).hom u') =
        ((infLocalCochainsInfl ι F).f n).hom (((cochainsComplex (infLocalLevelRep ι F)).iCycles n).hom w)) :
    (infLocalTransition K F E (infPlaceOfEmbedding ι F) (infPlaceOfEmbedding ι E) n).hom
      (((cochainsComplex (infLocalLevelRep ι F)).homologyπ n).hom w) = 0 := by sorry

alias «GroundTheory».«ProfCoh».«infLocalTransition_homologyπ_eq_zero» := P2M_GroundTheory_ProfCoh_infLocalTransition_homology__eq_zero_32d4ef67f3ba
