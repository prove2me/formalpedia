-- Prove2me | Theorems.hex_7a.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_cycle_c5687593b92b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_cycle_c5687593b92b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:38.630504+00:00
-- url     : https://prove2.me/theorems/7a54e71a-c570-405c-92b6-2a51aecefa0d
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub cycle c5687593b92b: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub cycle c5687593b92b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub cycle c5687593b92b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval sub cycle c5687593b92b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L38-L54

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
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
noncomputable section
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_cycle_c5687593b92b (n Z₁ Z₂ : Ideal (MRing ι R) → ℤ) (h₁ : (Function.support Z₁).Finite)
    (h₂ : (Function.support Z₂).Finite) :
    cycEval n Z₁ - cycEval n Z₂ = cycEval n (Z₁ - Z₂) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_sub_cycle» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_cycle_c5687593b92b
