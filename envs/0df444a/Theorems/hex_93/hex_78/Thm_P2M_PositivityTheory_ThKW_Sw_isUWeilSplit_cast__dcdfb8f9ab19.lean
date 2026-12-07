-- Prove2me | Theorems.hex_93.hex_78.Thm_P2M_PositivityTheory_ThKW_Sw_isUWeilSplit_cast__dcdfb8f9ab19
-- name    : P2M_PositivityTheory_ThKW_Sw_isUWeilSplit_cast__dcdfb8f9ab19
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:22.738368+00:00
-- url     : https://prove2.me/theorems/937853b9-5bfb-5d59-bfb3-d3916dc1e3d7
-- title:
--   P2 M Positivity Theory Th KW Sw is UWeil Split cast  dcdfb8f9ab19: P2 M Positivity Theory Th KW Sw is UWeil Split cast  dcdfb8f9ab19
-- statement:
--   The P2 M Positivity Theory Th KW Sw is UWeil Split cast  dcdfb8f9ab19 construction uses the P2 M Positivity Theory Th KW Sw is UWeil Split cast  dcdfb8f9ab19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L106-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousDualG.lean#L106-L116

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Invertible (2 : R)]

theorem P2M_PositivityTheory_ThKW_Sw_isUWeilSplit_cast__dcdfb8f9ab19 [TopologicalSpace R] [TopologicalSpace E] [IsModuleTopology R E] {C : GlobalTheory.WeilM.TestClass R}
    {ψ : AddChar R ℂ} {ξ ξ' : E} {J J' : Matrix β β E} (h : ξ • J = ξ' • J') {K : Matrix α α E} {κ : Type} [Fintype κ]
    {d : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp c ξ' K J') κ} {χ : Eˣ →* Circle} {ν : Type} [Fintype ν] [DecidableEq ν]
    {Cy : Matrix β ν E} {om : GlobalTheory.WeilM.UG c J' →* Module.End ℂ ((κ → R) → ℂ)}
    (hle : GlobalTheory.WeilM.UG c J ≤ GlobalTheory.WeilM.UG c J') (hL : GlobalTheory.WeilM.IsLagr c J Cy)
    (H : GlobalTheory.WeilM.IsUWeilSplit c C ψ ξ' K J' d χ Cy om) :
    GlobalTheory.WeilM.IsUWeilSplit c C ψ ξ K J (castD₂ c h d) χ Cy (om.comp (Subgroup.inclusion hle)) := by sorry

alias «PositivityTheory».«ThKW».«Sw».«isUWeilSplit_cast₂» := P2M_PositivityTheory_ThKW_Sw_isUWeilSplit_cast__dcdfb8f9ab19
