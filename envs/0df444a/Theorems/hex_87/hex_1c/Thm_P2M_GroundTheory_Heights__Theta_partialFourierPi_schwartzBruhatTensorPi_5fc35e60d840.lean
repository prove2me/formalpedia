-- Prove2me | Theorems.hex_87.hex_1c.Thm_P2M_GroundTheory_Heights__Theta_partialFourierPi_schwartzBruhatTensorPi_5fc35e60d840
-- name    : P2M_GroundTheory_Heights__Theta_partialFourierPi_schwartzBruhatTensorPi_5fc35e60d840
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:44.897025+00:00
-- url     : https://prove2.me/theorems/871c4bdd-7622-5dc7-baa9-946eb445e2e4
-- title:
--   P2 M Ground Theory Heights  Theta partial Fourier Pi schwartz Bruhat Tensor Pi 5fc35e60d840: P2 M Ground Theory Heights  Theta partial Fourier Pi schwartz Bruhat Tensor Pi 5fc35e60d840
-- statement:
--   The P2 M Ground Theory Heights  Theta partial Fourier Pi schwartz Bruhat Tensor Pi 5fc35e60d840 construction uses the P2 M Ground Theory Heights  Theta partial Fourier Pi schwartz Bruhat Tensor Pi 5fc35e60d840 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L112-L125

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

theorem P2M_GroundTheory_Heights__Theta_partialFourierPi_schwartzBruhatTensorPi_5fc35e60d840 (φ : 𝓢((ι ⊕ κ) → mixedSpace K, ℂ))
    (g : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ) :
    partialFourierPi (schwartzBruhatTensorPi φ g) =
      schwartzBruhatTensorPi (mixedPartialFourierSchwartz φ) (finitePartialFourier g) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«partialFourierPi_schwartzBruhatTensorPi» := P2M_GroundTheory_Heights__Theta_partialFourierPi_schwartzBruhatTensorPi_5fc35e60d840
