-- Prove2me | Theorems.hex_4e.hex_60.Thm_P2M_PositivityTheory_ThKW_isDblCoord_cast__b49a1d369d74
-- name    : P2M_PositivityTheory_ThKW_isDblCoord_cast__b49a1d369d74
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:45.823902+00:00
-- url     : https://prove2.me/theorems/4e602f1d-a2f0-5252-b4ef-eeaf26761b02
-- title:
--   P2 M Positivity Theory Th KW is Dbl Coord cast  b49a1d369d74: P2 M Positivity Theory Th KW is Dbl Coord cast  b49a1d369d74
-- statement:
--   The P2 M Positivity Theory Th KW is Dbl Coord cast  b49a1d369d74 construction uses the P2 M Positivity Theory Th KW is Dbl Coord cast  b49a1d369d74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/TargetDoubling.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/TargetDoubling.lean#L81-L85

import Mathlib
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Definitions.hex_8f.hex_35.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_TargetDoubling
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_61.hex_08.Thm_PositivityTheory_ThKW_Sw_smul_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_ThKW_isDblCoord_cast__b49a1d369d74 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Invertible (2 : R)] {ξ ξ' : A} {J J' : Matrix β β A} (h : ξ • J = ξ' • J')
    {K : Matrix α α A} {κ : Type} [Fintype κ] (d : Darboux (symp c ξ K J) κ) {dd : Darboux (symp c ξ' K (dbl J')) (κ ⊕ κ)}
    (H : IsDblCoord c ξ' K J' (GlobalTheory.WeilSchrodinger.transD c (Sw.castD c h (GlobalTheory.WeilSchrodinger.transD c d))) dd) :
    IsDblCoord c ξ K J d (Sw.castD₂ c (Sw.smul_dbl h) dd) := by sorry

alias «PositivityTheory».«ThKW».«isDblCoord_cast₂» := P2M_PositivityTheory_ThKW_isDblCoord_cast__b49a1d369d74
