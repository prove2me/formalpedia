-- Prove2me | Theorems.hex_9a.hex_71.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_natAdd_23547861ac3d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_natAdd_23547861ac3d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:53:23.971046+00:00
-- url     : https://prove2.me/theorems/9a716383-b7e8-412f-a79a-e746f9ddb9ab
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR closure Form nat Add 23547861ac3d: P2 M Ground Theory Heights  Heights Numbers DVR closure Form nat Add 23547861ac3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR closure Form nat Add 23547861ac3d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR closure Form nat Add 23547861ac3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L221-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L221-L223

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_natAdd_23547861ac3d (h : MRing (bundleIdx (bundleIdx ι M) M') R) (F : Fin m → MRing ι R) (j : Fin m) :
    closureForm M M' h F (Fin.natAdd 1 j) = liftPairForm M M' (F j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«closureForm_natAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_natAdd_23547861ac3d
