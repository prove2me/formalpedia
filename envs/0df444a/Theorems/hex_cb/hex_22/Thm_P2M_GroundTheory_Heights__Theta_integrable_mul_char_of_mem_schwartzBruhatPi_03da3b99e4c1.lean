-- Prove2me | Theorems.hex_cb.hex_22.Thm_P2M_GroundTheory_Heights__Theta_integrable_mul_char_of_mem_schwartzBruhatPi_03da3b99e4c1
-- name    : P2M_GroundTheory_Heights__Theta_integrable_mul_char_of_mem_schwartzBruhatPi_03da3b99e4c1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:59.147054+00:00
-- url     : https://prove2.me/theorems/cb22530a-08cc-4ff0-8763-9574e4b673fe
-- title:
--   P2 M Ground Theory Heights  Theta integrable mul char of mem schwartz Bruhat Pi 03da3b99e4c1: P2 M Ground Theory Heights  Theta integrable mul char of mem schwartz Bruhat Pi 03da3b99e4c1
-- statement:
--   The P2 M Ground Theory Heights  Theta integrable mul char of mem schwartz Bruhat Pi 03da3b99e4c1 construction uses the P2 M Ground Theory Heights  Theta integrable mul char of mem schwartz Bruhat Pi 03da3b99e4c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilBox.lean#L67-L71

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι]
variable [MeasurableSpace F] [BorelSpace F]
variable {ψ : AddChar F Circle}
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ

theorem P2M_GroundTheory_Heights__Theta_integrable_mul_char_of_mem_schwartzBruhatPi_03da3b99e4c1 {f : (ι → F) → ℂ}
    (hf : f ∈ schwartzBruhatPi F ι) (y : ι → F) :
    Integrable (fun x => f x * (ψ (x ⬝ᵥ y) : ℂ)) (selfDualPi ι ψ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«integrable_mul_char_of_mem_schwartzBruhatPi» := P2M_GroundTheory_Heights__Theta_integrable_mul_char_of_mem_schwartzBruhatPi_03da3b99e4c1
