-- Prove2me | Theorems.hex_7f.hex_45.Thm_P2M_GroundTheory_Heights__Theta_tsum_sumElim_7581867ebae1
-- name    : P2M_GroundTheory_Heights__Theta_tsum_sumElim_7581867ebae1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:43.454605+00:00
-- url     : https://prove2.me/theorems/7f45c72f-a24f-5792-a3b9-1e2d467dd0c9
-- title:
--   P2 M Ground Theory Heights  Theta tsum sum Elim 7581867ebae1: P2 M Ground Theory Heights  Theta tsum sum Elim 7581867ebae1
-- statement:
--   The P2 M Ground Theory Heights  Theta tsum sum Elim 7581867ebae1 construction uses the P2 M Ground Theory Heights  Theta tsum sum Elim 7581867ebae1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L165-L171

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

theorem P2M_GroundTheory_Heights__Theta_tsum_sumElim_7581867ebae1 {f : ((ι ⊕ κ) → K) → ℂ} (hf : Summable fun ξ ↦ ‖f ξ‖) :
    ∑' ξ, f ξ = ∑' c : ι → K, ∑' η : κ → K, f (Sum.elim c η) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«tsum_sumElim» := P2M_GroundTheory_Heights__Theta_tsum_sumElim_7581867ebae1
