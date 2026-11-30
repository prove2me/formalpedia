-- Prove2me | Theorems.hex_d5.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_1ff2acf1daf6
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_1ff2acf1daf6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:53:52.061993+00:00
-- url     : https://prove2.me/theorems/d5b3b612-42b3-57c8-a17a-b1f1549bb70a
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cut list 1ff2acf1daf6: P2 M Ground Theory Heights  Heights Numbers DVR cut list 1ff2acf1daf6
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cut list 1ff2acf1daf6 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cut list 1ff2acf1daf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L109-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L109-L119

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_1ff2acf1daf6 (hC3 : CutByEffectiveDivisor.Statement.{0}) (hϖ : Irreducible ϖ) {P : Ideal (MRing ι O)}
    {b : K → ℤ} {f g : MRing ι O} (hD : IsVerticalDivisor P ϖ b f g) {c : K → ℕ} {s : MRing ι O}
    (hs : IsMultiHomog s c) (hsP : s ∉ P)
    (hgen : ∀ H, divCycle P s H ≠ 0 → (C ϖ : MRing ι O) ∉ H → IsVerticalDivisor H ϖ b f g)
    (l : List (K → ℤ)) (hP : IsModelOver P (l.length + 1)) :
    cycEval (fun G => vNumL G ((fun k => (c k : ℤ)) :: l)) (ratDiv P f g) =
      cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then vNumL W (b :: l)
        else cycEval (fun G => vNumL G l) (ratDiv W f g)) (divCycle P s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cut_list» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cut_list_1ff2acf1daf6
