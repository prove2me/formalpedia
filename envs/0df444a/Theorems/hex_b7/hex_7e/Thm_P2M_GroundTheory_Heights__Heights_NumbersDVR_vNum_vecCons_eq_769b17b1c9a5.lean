-- Prove2me | Theorems.hex_b7.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNum_vecCons_eq_769b17b1c9a5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_vNum_vecCons_eq_769b17b1c9a5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:39:56.779171+00:00
-- url     : https://prove2.me/theorems/b77efdbb-2728-5a28-8a06-99f70b9799e8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR v Num vec Cons eq 769b17b1c9a5: P2 M Ground Theory Heights  Heights Numbers DVR v Num vec Cons eq 769b17b1c9a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR v Num vec Cons eq 769b17b1c9a5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR v Num vec Cons eq 769b17b1c9a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumberExpansionKoszul.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumberExpansionKoszul.lean#L207-L212

import Mathlib
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_62.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMixedDiffLinear
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_78.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionKoszul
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
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_vNum_vecCons_eq_769b17b1c9a5 (W : Ideal (MRing ι O)) {k : ℕ} (b : K → ℤ) (L : Fin k → K → ℤ) :
    vNum W (Matrix.vecCons b L) = vNumL W (b :: List.ofFn L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«vNum_vecCons_eq» := P2M_GroundTheory_Heights__Heights_NumbersDVR_vNum_vecCons_eq_769b17b1c9a5
