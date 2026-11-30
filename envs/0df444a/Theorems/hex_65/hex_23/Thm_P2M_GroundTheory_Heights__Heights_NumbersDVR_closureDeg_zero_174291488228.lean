-- Prove2me | Theorems.hex_65.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_zero_174291488228
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_zero_174291488228
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:53:31.81682+00:00
-- url     : https://prove2.me/theorems/652341ab-63fc-4308-acf2-a5de4c96a27e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR closure Deg zero 174291488228: P2 M Ground Theory Heights  Heights Numbers DVR closure Deg zero 174291488228
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR closure Deg zero 174291488228 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR closure Deg zero 174291488228 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L225-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L225-L227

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
variable {K : Type} {ι : K → Type} {R : Type} [CommRing R] {M M' m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_zero_174291488228 (ζ : Option (Option K) → ℤ) (L : Fin m → K → ℤ) :
    closureDeg ζ L (Fin.castAdd m 0) = ζ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«closureDeg_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_zero_174291488228
