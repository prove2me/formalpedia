-- Prove2me | Theorems.hex_cb.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ratDiv_eq_of_sub_mem_c90ebc76b194
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ratDiv_eq_of_sub_mem_c90ebc76b194
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:42.094801+00:00
-- url     : https://prove2.me/theorems/cb9407da-cb86-5ed3-a026-4aa6f4717d90
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR rat Div eq of sub mem c90ebc76b194: P2 M Ground Theory Heights  Heights Numbers DVR rat Div eq of sub mem c90ebc76b194
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR rat Div eq of sub mem c90ebc76b194 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR rat Div eq of sub mem c90ebc76b194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L142-L151

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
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
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O]
variable [IsDomain O] [IsDiscreteValuationRing O] [Fintype K] [∀ k, Fintype (ι k)]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ratDiv_eq_of_sub_mem_c90ebc76b194 {P : Ideal (MRing ι O)} [P.IsPrime] {f g f' g' : MRing ι O} (hf : f ∉ P)
    (hg : g ∉ P) (hf' : f' ∉ P) (hg' : g' ∉ P) (h : f * g' - f' * g ∈ P) :
    ratDiv P f g = ratDiv P f' g' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ratDiv_eq_of_sub_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ratDiv_eq_of_sub_mem_c90ebc76b194
