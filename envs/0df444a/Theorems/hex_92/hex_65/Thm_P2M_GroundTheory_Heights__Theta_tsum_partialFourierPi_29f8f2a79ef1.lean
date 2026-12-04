-- Prove2me | Theorems.hex_92.hex_65.Thm_P2M_GroundTheory_Heights__Theta_tsum_partialFourierPi_29f8f2a79ef1
-- name    : P2M_GroundTheory_Heights__Theta_tsum_partialFourierPi_29f8f2a79ef1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:57.384928+00:00
-- url     : https://prove2.me/theorems/926504be-015b-5d28-a16d-1e7a6e6a2e48
-- title:
--   P2 M Ground Theory Heights  Theta tsum partial Fourier Pi 29f8f2a79ef1: P2 M Ground Theory Heights  Theta tsum partial Fourier Pi 29f8f2a79ef1
-- statement:
--   The P2 M Ground Theory Heights  Theta tsum partial Fourier Pi 29f8f2a79ef1 construction uses the P2 M Ground Theory Heights  Theta tsum partial Fourier Pi 29f8f2a79ef1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L173-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L173-L181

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

theorem P2M_GroundTheory_Heights__Theta_tsum_partialFourierPi_29f8f2a79ef1 {F : ((ι ⊕ κ) → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K (ι ⊕ κ)) :
    ∑' ξ : (ι ⊕ κ) → K, partialFourierPi F (fun s ↦ algebraMap K 𝔸[K] (ξ s)) =
      ∑' ξ : (ι ⊕ κ) → K, F (fun s ↦ algebraMap K 𝔸[K] (ξ s)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«tsum_partialFourierPi» := P2M_GroundTheory_Heights__Theta_tsum_partialFourierPi_29f8f2a79ef1
