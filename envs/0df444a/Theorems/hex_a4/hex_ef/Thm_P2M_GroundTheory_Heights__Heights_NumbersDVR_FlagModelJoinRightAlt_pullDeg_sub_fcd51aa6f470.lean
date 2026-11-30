-- Prove2me | Theorems.hex_a4.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_pullDeg_sub_fcd51aa6f470
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_pullDeg_sub_fcd51aa6f470
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:03:45.754795+00:00
-- url     : https://prove2.me/theorems/a4ef1fbb-d4a0-5c8d-a63e-c95680f3d07d
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt pull Deg sub fcd51aa6f470: P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt pull Deg sub fcd51aa6f470
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt pull Deg sub fcd51aa6f470 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt pull Deg sub fcd51aa6f470 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinRight.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinRight.lean#L26-L29

import Mathlib
import Definitions.hex_b5.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSubAlt
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_4a.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisTail
import Definitions.hex_92.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreTer
import Definitions.hex_f5.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinRight
import Theorems.hex_8d.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_pullDeg_sub_2c1b4682dd90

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
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord pullDeg liftVar midDeg midVar FlagModel)
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelJoinRightAlt
variable {K K' K₂ : Type} {ι : K → Type} {ι' : K' → Type} {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_pullDeg_sub_fcd51aa6f470 (a b : K → ℤ) :
    pullDeg (K' := K') a - pullDeg (K' := K') b = pullDeg (K' := K') (a - b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagModelJoinRightAlt».«pullDeg_sub» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_pullDeg_sub_fcd51aa6f470
