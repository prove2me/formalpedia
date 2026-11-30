-- Prove2me | Theorems.hex_b3.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_of_isHomogeneous_zero_b2f9db29192c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_of_isHomogeneous_zero_b2f9db29192c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:53:38.402374+00:00
-- url     : https://prove2.me/theorems/b3ec8f84-89b4-59c6-b89a-75593bb08327
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR class Num of is Homogeneous zero b2f9db29192c: P2 M Ground Theory Heights  Heights Numbers DVR class Num of is Homogeneous zero b2f9db29192c
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR class Num of is Homogeneous zero b2f9db29192c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR class Num of is Homogeneous zero b2f9db29192c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L269-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L269-L278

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_of_isHomogeneous_zero_b2f9db29192c {σ : Type*} (z z' : σ → K → ℤ) {A : MvPolynomial σ ℤ}
    (hA : A.IsHomogeneous 0) (Q : List (K → ℤ)) (W : Ideal (MRing ι O)) :
    classNum z A Q W = classNum z' A Q W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«classNum_of_isHomogeneous_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_of_isHomogeneous_zero_b2f9db29192c
