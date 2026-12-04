-- Prove2me | Theorems.hex_b7.hex_c1.Thm_P2M_GroundTheory_ProfCoh_localTransition_homology__eq_zero_4905243a4893
-- name    : P2M_GroundTheory_ProfCoh_localTransition_homology__eq_zero_4905243a4893
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:21.036278+00:00
-- url     : https://prove2.me/theorems/b7c186e5-2c1a-5549-9454-d966c78a5db6
-- title:
--   P2 M Ground Theory Prof Coh local Transition homology  eq zero 4905243a4893: P2 M Ground Theory Prof Coh local Transition homology  eq zero 4905243a4893
-- statement:
--   The P2 M Ground Theory Prof Coh local Transition homology  eq zero 4905243a4893 construction uses the P2 M Ground Theory Prof Coh local Transition homology  eq zero 4905243a4893 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L232-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/Colimit.lean#L232-L252

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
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
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable {F M E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ M)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [Fact (M ≤ E)] [F.1.fixingSubgroup.Normal] [M.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
set_option maxHeartbeats 4000000

theorem P2M_GroundTheory_ProfCoh_localTransition_homology__eq_zero_4905243a4893 (n : ℕ) (w : (cochainsComplex (localLevelRep ι F)).cycles n)
    (u' : (cochainsComplex (localLevelRep ι M)).X ((ComplexShape.up ℕ).prev n))
    (hu : ((cochainsComplex (galUnitsZ (v.adicCompletion K.1)
        (AlgebraicClosure (v.adicCompletion K.1)))).d _ n).hom (((localCochainsInfl ι M).f _).hom u') =
        ((localCochainsInfl ι F).f n).hom (((cochainsComplex (localLevelRep ι F)).iCycles n).hom w)) :
    (localTransition K F E (placeOfEmbedding ι F) (placeOfEmbedding ι E) n).hom
      (((cochainsComplex (localLevelRep ι F)).homologyπ n).hom w) = 0 := by sorry

alias «GroundTheory».«ProfCoh».«localTransition_homologyπ_eq_zero» := P2M_GroundTheory_ProfCoh_localTransition_homology__eq_zero_4905243a4893
