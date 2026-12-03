-- Prove2me | Theorems.hex_ca.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ratDiv_map_1d4220fd8eb5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ratDiv_map_1d4220fd8eb5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T04:53:22.212174+00:00
-- url     : https://prove2.me/theorems/ca4937cd-4949-5d2b-8eb1-1ac2b20ce1ff
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel rat Div map 1d4220fd8eb5: P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel rat Div map 1d4220fd8eb5
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel rat Div map 1d4220fd8eb5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel rat Div map 1d4220fd8eb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumberRelabel.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumberRelabel.lean#L98-L102

import Mathlib
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPairNumberRelabel
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiHomog
import Definitions.hex_b5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiProjPrime
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Theorems.hex_f9.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ratDiv_map_64803beba3bf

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
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
variable {K₁ K₂ : Type} {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} {R : Type} [CommRing R]
  (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k))
variable (e : K₁ ≃ K₂)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ratDiv_map_1d4220fd8eb5 (hσ : ∀ v, (σ v).1 = e v.1) (P W : Ideal (MRing ι₁ R)) (f g : MRing ι₁ R) :
    ratDiv (P.map (ren (R := R) σ : MRing ι₁ R →+* MRing ι₂ R)) (rename σ f) (rename σ g)
        (W.map (ren (R := R) σ : MRing ι₁ R →+* MRing ι₂ R)) = ratDiv P f g W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PairNumberRelabel».«ratDiv_map» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ratDiv_map_1d4220fd8eb5
