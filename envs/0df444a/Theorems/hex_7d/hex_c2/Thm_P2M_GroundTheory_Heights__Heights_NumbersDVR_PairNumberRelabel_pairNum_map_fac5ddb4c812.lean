-- Prove2me | Theorems.hex_7d.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_pairNum_map_fac5ddb4c812
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_pairNum_map_fac5ddb4c812
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:32.693279+00:00
-- url     : https://prove2.me/theorems/7dc24edd-1fad-5f32-8bbf-01b486210186
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel pair Num map fac5ddb4c812: P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel pair Num map fac5ddb4c812
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel pair Num map fac5ddb4c812 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel pair Num map fac5ddb4c812 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumberRelabel.lean#L266-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumberRelabel.lean#L266-L283

import Mathlib
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPairNumberRelabel
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiHomog
import Definitions.hex_b5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiProjPrime
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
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
variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (e : K₁ ≃ K₂) (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k))

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_pairNum_map_fac5ddb4c812 (hσ : ∀ v, (σ v).1 = e v.1) (P : Ideal (MRing ι₁ O)) {n : ℕ}
    (x x' : Fin n → K₂ → ℤ) (f g : Fin n → MRing ι₁ O)
    (Gs : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ) (Q : List (K₂ → ℤ)) :
    pairNum (P.map (ren (R := O) σ : MRing ι₁ O →+* MRing ι₂ O)) x x' (fun i => rename σ (f i))
        (fun i => rename σ (g i)) Gs Q =
      pairNum P (fun i => x i ∘ e) (fun i => x' i ∘ e) f g Gs (Q.map (· ∘ e)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PairNumberRelabel».«pairNum_map» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_pairNum_map_fac5ddb4c812
