-- Prove2me | Theorems.hex_4b.hex_52.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_C_of_isHomogeneous_zero_8eaf1b791fb3
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_C_of_isHomogeneous_zero_8eaf1b791fb3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:53:55.036252+00:00
-- url     : https://prove2.me/theorems/4b529c99-2b56-4354-a9e2-89413eb6d67f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eq C of is Homogeneous zero 8eaf1b791fb3: P2 M Ground Theory Heights  Heights Numbers DVR eq C of is Homogeneous zero 8eaf1b791fb3
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eq C of is Homogeneous zero 8eaf1b791fb3 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eq C of is Homogeneous zero 8eaf1b791fb3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L260-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L260-L267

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_C_of_isHomogeneous_zero_8eaf1b791fb3 {σ : Type*} {A : MvPolynomial σ ℤ} (hA : A.IsHomogeneous 0) :
    A = C (A.coeff 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eq_C_of_isHomogeneous_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eq_C_of_isHomogeneous_zero_8eaf1b791fb3
