-- Prove2me | Theorems.hex_af.hex_51.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_add_expansion_396860ae8a73
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_add_expansion_396860ae8a73
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:40:11.606912+00:00
-- url     : https://prove2.me/theorems/af51a40d-ccd2-4b88-aa9e-fb977c22e2e5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Num add expansion 396860ae8a73: P2 M Ground Theory Heights  Heights Numbers DVR pair Num add expansion 396860ae8a73
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Num add expansion 396860ae8a73 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Num add expansion 396860ae8a73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreClosureNumber.lean#L121-L124

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_add_expansion_396860ae8a73 {m : ℕ} (P : Ideal (MRing ι O)) (x x' : Fin m → K → ℤ)
    (f g : Fin m → MRing ι O) (Gs Hs : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℤ) (Q : List (K → ℤ)) :
    pairNum P x x' f g (Gs + Hs) Q = pairNum P x x' f g Gs Q + pairNum P x x' f g Hs Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairNum_add_expansion» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_add_expansion_396860ae8a73
