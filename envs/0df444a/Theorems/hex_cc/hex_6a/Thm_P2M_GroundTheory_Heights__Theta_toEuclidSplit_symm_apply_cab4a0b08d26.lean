-- Prove2me | Theorems.hex_cc.hex_6a.Thm_P2M_GroundTheory_Heights__Theta_toEuclidSplit_symm_apply_cab4a0b08d26
-- name    : P2M_GroundTheory_Heights__Theta_toEuclidSplit_symm_apply_cab4a0b08d26
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:41.135683+00:00
-- url     : https://prove2.me/theorems/cc6a525c-5555-5ee8-98d7-5e36ef4f0a02
-- title:
--   P2 M Ground Theory Heights  Theta to Euclid Split symm apply cab4a0b08d26: P2 M Ground Theory Heights  Theta to Euclid Split symm apply cab4a0b08d26
-- statement:
--   The P2 M Ground Theory Heights  Theta to Euclid Split symm apply cab4a0b08d26 construction uses the P2 M Ground Theory Heights  Theta to Euclid Split symm apply cab4a0b08d26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L32-L33

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  Module
open scoped NumberField.AdeleRing SchwartzMap FourierTransform Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem P2M_GroundTheory_Heights__Theta_toEuclidSplit_symm_apply_cab4a0b08d26 (a : ι → mixedSpace K) (v : EuclidPi K κ) :
    (toEuclidSplit K ι κ).symm (a, v) = Sum.elim a ((toEuclidPi K).symm v) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«toEuclidSplit_symm_apply» := P2M_GroundTheory_Heights__Theta_toEuclidSplit_symm_apply_cab4a0b08d26
