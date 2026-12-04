-- Prove2me | Theorems.hex_93.hex_13.Thm_P2M_GroundTheory_Heights__Theta_algebraMap_sumElim_710d399f49d2
-- name    : P2M_GroundTheory_Heights__Theta_algebraMap_sumElim_710d399f49d2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:24.265778+00:00
-- url     : https://prove2.me/theorems/93130643-9c2d-50e0-aca8-f34479298768
-- title:
--   P2 M Ground Theory Heights  Theta algebra Map sum Elim 710d399f49d2: P2 M Ground Theory Heights  Theta algebra Map sum Elim 710d399f49d2
-- statement:
--   The P2 M Ground Theory Heights  Theta algebra Map sum Elim 710d399f49d2 construction uses the P2 M Ground Theory Heights  Theta algebra Map sum Elim 710d399f49d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L159-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L159-L163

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

theorem P2M_GroundTheory_Heights__Theta_algebraMap_sumElim_710d399f49d2 (c : ι → K) (η : κ → K) :
    (fun s ↦ algebraMap K 𝔸[K] ((Sum.elim c η : (ι ⊕ κ) → K) s)) =
      Sum.elim (fun i ↦ algebraMap K 𝔸[K] (c i)) (fun k ↦ algebraMap K 𝔸[K] (η k)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«algebraMap_sumElim» := P2M_GroundTheory_Heights__Theta_algebraMap_sumElim_710d399f49d2
