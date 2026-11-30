-- Prove2me | Theorems.hex_82.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelValueIndependence_pullDeg_sub_6e03d24d76f9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelValueIndependence_pullDeg_sub_6e03d24d76f9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:14:44.306869+00:00
-- url     : https://prove2.me/theorems/828ace04-1bd5-51f5-9434-767e57748570
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Value Independence pull Deg sub 6e03d24d76f9: P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Value Independence pull Deg sub 6e03
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Value Independence pull Deg sub 6e03d24d76f9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Value Independence pull Deg sub 6e03d24d76f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelValueIndep.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelValueIndep.lean#L20-L24

import Mathlib
import Definitions.hex_3a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitBis
import Definitions.hex_9a.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisLast
import Definitions.hex_03.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisExtra
import Definitions.hex_ae.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelValueIndep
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
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelValueIndependence

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelValueIndependence_pullDeg_sub_6e03d24d76f9 {K K' : Type} (a b : K → ℤ) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.pullDeg (K' := K') (a - b) =
      IndefiniteRowSideFullHecke.NumbersDVR.Bundles.pullDeg (K' := K') a - IndefiniteRowSideFullHecke.NumbersDVR.Bundles.pullDeg (K' := K') b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagModelValueIndependence».«pullDeg_sub» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelValueIndependence_pullDeg_sub_6e03d24d76f9
