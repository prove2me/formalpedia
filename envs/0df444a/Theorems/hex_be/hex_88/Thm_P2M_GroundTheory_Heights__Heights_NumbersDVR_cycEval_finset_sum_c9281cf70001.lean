-- Prove2me | Theorems.hex_be.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_finset_sum_c9281cf70001
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_finset_sum_c9281cf70001
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:21.60779+00:00
-- url     : https://prove2.me/theorems/be884b7b-8a6e-5a9e-9b99-2c5a659a1117
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval finset sum c9281cf70001: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval finset sum c9281cf70001
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval finset sum c9281cf70001 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval finset sum c9281cf70001 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L29-L36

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_finset_sum_c9281cf70001 {α : Type*} (S : Finset α) (F : α → Ideal (MRing ι R) → ℤ)
    (Z : Ideal (MRing ι R) → ℤ) (hZ : (Function.support Z).Finite) :
    cycEval (fun W => ∑ a ∈ S, F a W) Z = ∑ a ∈ S, cycEval (F a) Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_finset_sum» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_finset_sum_c9281cf70001
