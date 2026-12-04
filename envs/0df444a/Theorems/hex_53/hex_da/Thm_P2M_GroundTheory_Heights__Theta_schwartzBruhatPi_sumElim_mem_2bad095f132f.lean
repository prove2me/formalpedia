-- Prove2me | Theorems.hex_53.hex_da.Thm_P2M_GroundTheory_Heights__Theta_schwartzBruhatPi_sumElim_mem_2bad095f132f
-- name    : P2M_GroundTheory_Heights__Theta_schwartzBruhatPi_sumElim_mem_2bad095f132f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:52:58.519132+00:00
-- url     : https://prove2.me/theorems/53dad35b-1ec4-5654-8b11-604e262ad1b7
-- title:
--   P2 M Ground Theory Heights  Theta schwartz Bruhat Pi sum Elim mem 2bad095f132f: P2 M Ground Theory Heights  Theta schwartz Bruhat Pi sum Elim mem 2bad095f132f
-- statement:
--   The P2 M Ground Theory Heights  Theta schwartz Bruhat Pi sum Elim mem 2bad095f132f construction uses the P2 M Ground Theory Heights  Theta schwartz Bruhat Pi sum Elim mem 2bad095f132f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L86-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L86-L102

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

theorem P2M_GroundTheory_Heights__Theta_schwartzBruhatPi_sumElim_mem_2bad095f132f {F : ((ι ⊕ κ) → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhatPi K (ι ⊕ κ)) (a : ι → 𝔸[K]) :
    (fun x : κ → 𝔸[K] ↦ F (Sum.elim a x)) ∈ schwartzBruhatPi K κ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«schwartzBruhatPi_sumElim_mem» := P2M_GroundTheory_Heights__Theta_schwartzBruhatPi_sumElim_mem_2bad095f132f
