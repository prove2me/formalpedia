-- Prove2me | Theorems.hex_7a.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_mul_pairSum_e0ebaef49096
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_mul_pairSum_e0ebaef49096
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:01.025863+00:00
-- url     : https://prove2.me/theorems/7a56db87-1be4-437f-853d-a424639a8e1c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Num mul pair Sum e0ebaef49096: P2 M Ground Theory Heights  Heights Numbers DVR pair Num mul pair Sum e0ebaef49096
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Num mul pair Sum e0ebaef49096 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Num mul pair Sum e0ebaef49096 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L301-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L301-L319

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
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]
variable [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_mul_pairSum_e0ebaef49096 {ϖ : O} (hϖ : Irreducible ϖ) {P : Ideal (MRing ι O)} {e : ℕ} (hP : IsModelOver P (e + 1))
    {r : ℕ} (z z' : Fin r → K → ℤ) (fs gs : Fin r → MRing ι O)
    (hD : ∀ i, IsVerticalDivisor P ϖ (z i - z' i) (fs i) (gs i)) (a b : Fin r) {t : ℕ}
    {Bs : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℤ} (hBs : ∀ i, (Bs i).IsHomogeneous t) (Q : List (K → ℤ))
    (hQ : e ≤ t + Q.length) :
    pairNum P z z' fs gs (fun i => (X (Sum.inr a) + X (Sum.inr b)) * Bs i) Q =
      pairNum P z z' fs gs Bs ((z' a + z' b) :: Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairNum_mul_pairSum» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_mul_pairSum_e0ebaef49096
