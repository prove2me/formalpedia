-- Prove2me | Theorems.hex_95.hex_e4.Thm_P2M_GroundTheory_Heights__Theta_infPartPi_sumElim_7b95e5be02a1
-- name    : P2M_GroundTheory_Heights__Theta_infPartPi_sumElim_7b95e5be02a1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:36.429168+00:00
-- url     : https://prove2.me/theorems/95e42e2b-1eff-5f6d-9fb8-54e65da9b063
-- title:
--   P2 M Ground Theory Heights  Theta inf Part Pi sum Elim 7b95e5be02a1: P2 M Ground Theory Heights  Theta inf Part Pi sum Elim 7b95e5be02a1
-- statement:
--   The P2 M Ground Theory Heights  Theta inf Part Pi sum Elim 7b95e5be02a1 construction uses the P2 M Ground Theory Heights  Theta inf Part Pi sum Elim 7b95e5be02a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L76-L79

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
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
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_infPartPi_sumElim_7b95e5be02a1 (a : ι → 𝔸[K]) (x : κ → 𝔸[K]) :
    infPartPi (Sum.elim a x : (ι ⊕ κ) → 𝔸[K]) = Sum.elim (infPartPi a) (infPartPi x) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«infPartPi_sumElim» := P2M_GroundTheory_Heights__Theta_infPartPi_sumElim_7b95e5be02a1
