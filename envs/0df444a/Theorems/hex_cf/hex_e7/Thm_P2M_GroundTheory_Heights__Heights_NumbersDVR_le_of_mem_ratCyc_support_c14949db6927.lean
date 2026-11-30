-- Prove2me | Theorems.hex_cf.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_mem_ratCyc_support_c14949db6927
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_mem_ratCyc_support_c14949db6927
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:14.154131+00:00
-- url     : https://prove2.me/theorems/cfe7e73a-bc32-539d-bf18-0da4a883a6a3
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR le of mem rat Cyc support c14949db6927: P2 M Ground Theory Heights  Heights Numbers DVR le of mem rat Cyc support c14949db6927
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR le of mem rat Cyc support c14949db6927 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR le of mem rat Cyc support c14949db6927 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagVertSymmIndep.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagVertSymmIndep.lean#L12-L30

import Mathlib
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
import Definitions.hex_4a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagVertSymmIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_mem_ratCyc_support_c14949db6927 {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type}
    [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRingOver O ι)}
    {f g : ReciprocityTheory.ChartRestriction.G.Geo.MRingOver O ι} {W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRingOver O ι)}
    (hW : W ∈ (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.ratCyc O P f g).support) : P ≤ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«le_of_mem_ratCyc_support» := P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_mem_ratCyc_support_c14949db6927
