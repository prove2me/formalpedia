-- Prove2me | Theorems.hex_51.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_natAdd_c94f627808bc
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_natAdd_c94f627808bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:53:45.042427+00:00
-- url     : https://prove2.me/theorems/516ad83c-da28-596a-a177-fbfa329fb038
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR closure Deg nat Add c94f627808bc: P2 M Ground Theory Heights  Heights Numbers DVR closure Deg nat Add c94f627808bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR closure Deg nat Add c94f627808bc construction uses the P2 M Ground Theory Heights  Heights Numbers DVR closure Deg nat Add c94f627808bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L229-L231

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_natAdd_c94f627808bc (ζ : Option (Option K) → ℤ) (L : Fin m → K → ℤ) (j : Fin m) :
    closureDeg ζ L (Fin.natAdd 1 j) = liftPairDeg (L j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«closureDeg_natAdd» := P2M_GroundTheory_Heights__Heights_NumbersDVR_closureDeg_natAdd_c94f627808bc
