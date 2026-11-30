-- Prove2me | Theorems.hex_b3.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midVar_comp_liftVar_15c85cb1e3ae
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midVar_comp_liftVar_15c85cb1e3ae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:03:23.69053+00:00
-- url     : https://prove2.me/theorems/b3493276-6631-5a04-94e4-ffac10c3f5f7
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Var comp lift Var 15c85cb1e3ae: P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Var comp lif
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Var comp lift Var 15c85cb1e3ae construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Right Alt mid Var comp lift Var 15c85cb1e3ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinRight.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinRight.lean#L22-L24

import Mathlib
import Definitions.hex_b5.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSubAlt
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_4a.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisTail
import Definitions.hex_92.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreTer
import Definitions.hex_f5.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinRight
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midVar_comp_liftVar_15c85cb1e3ae :
    midVar (ι := ι) (ι' := ι') ι₂ ∘ liftVar ι' = liftVar (Sum.elim ι₂ ι') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagModelJoinRightAlt».«midVar_comp_liftVar» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinRightAlt_midVar_comp_liftVar_15c85cb1e3ae
