-- Prove2me | Theorems.hex_cd.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cut_section_0b7997bbf46b
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cut_section_0b7997bbf46b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:10.781851+00:00
-- url     : https://prove2.me/theorems/cdb56fff-9031-50f6-84d6-480394e1d867
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pair Num cut section 0b7997bbf46b: P2 M Ground Theory Heights  Heights Numbers DVR pair Num cut section 0b7997bbf46b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pair Num cut section 0b7997bbf46b construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pair Num cut section 0b7997bbf46b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L152-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L152-L243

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cut_section_0b7997bbf46b (hC3 : CutByEffectiveDivisor.Statement.{0}) (hϖ : Irreducible ϖ)
    {P : Ideal (MRing ι O)} {e : ℕ} (hP : IsModelOver P (e + 1)) {r : ℕ} (z z' : Fin r → K → ℤ)
    (fs gs : Fin r → MRing ι O) (hD : ∀ i, IsVerticalDivisor P ϖ (z i - z' i) (fs i) (gs i))
    {cs ch : K → ℕ} {s h : MRing ι O} (hs : IsMultiHomog s cs) (hh : IsMultiHomog h ch) (hsP : s ∉ P)
    (hhP : h ∉ P)
    (hgen : ∀ H, (divCycle P s H ≠ 0 ∨ divCycle P h H ≠ 0) → (C ϖ : MRing ι O) ∉ H →
      ∀ i, IsVerticalDivisor H ϖ (z i - z' i) (fs i) (gs i))
    {m : ℕ} (hm : 1 ≤ m) {A : MvPolynomial (Fin r) ℤ} {Bs : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℤ}
    (hBs : IsPairExpansion m A Bs) (Q : List (K → ℤ)) (hQ : Q.length + m = e + 1) :
    pairNum P z z' fs gs Bs ((fun k => (cs k : ℤ) - ch k) :: Q) =
      cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then classNum z A Q W - classNum z' A Q W
        else pairNum W z z' fs gs Bs Q) (ratDiv P s h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pairNum_cut_section» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_cut_section_0b7997bbf46b
