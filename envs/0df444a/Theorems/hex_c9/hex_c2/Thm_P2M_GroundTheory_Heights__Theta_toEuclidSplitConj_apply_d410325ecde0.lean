-- Prove2me | Theorems.hex_c9.hex_c2.Thm_P2M_GroundTheory_Heights__Theta_toEuclidSplitConj_apply_d410325ecde0
-- name    : P2M_GroundTheory_Heights__Theta_toEuclidSplitConj_apply_d410325ecde0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:45.777482+00:00
-- url     : https://prove2.me/theorems/c9c25aae-9ed8-59d9-8530-a0a1db2f79c2
-- title:
--   P2 M Ground Theory Heights  Theta to Euclid Split Conj apply d410325ecde0: P2 M Ground Theory Heights  Theta to Euclid Split Conj apply d410325ecde0
-- statement:
--   The P2 M Ground Theory Heights  Theta to Euclid Split Conj apply d410325ecde0 construction uses the P2 M Ground Theory Heights  Theta to Euclid Split Conj apply d410325ecde0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L29-L30

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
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

theorem P2M_GroundTheory_Heights__Theta_toEuclidSplitConj_apply_d410325ecde0 (x : (ι ⊕ κ) → mixedSpace K) :
    toEuclidSplitConj K ι κ x = (fun i ↦ x (.inl i), toEuclidPiConj K fun k ↦ x (.inr k)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«toEuclidSplitConj_apply» := P2M_GroundTheory_Heights__Theta_toEuclidSplitConj_apply_d410325ecde0
