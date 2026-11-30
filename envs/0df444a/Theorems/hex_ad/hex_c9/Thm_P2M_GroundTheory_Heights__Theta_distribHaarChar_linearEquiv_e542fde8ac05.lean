-- Prove2me | Theorems.hex_ad.hex_c9.Thm_P2M_GroundTheory_Heights__Theta_distribHaarChar_linearEquiv_e542fde8ac05
-- name    : P2M_GroundTheory_Heights__Theta_distribHaarChar_linearEquiv_e542fde8ac05
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:48:53.439923+00:00
-- url     : https://prove2.me/theorems/adc9b4b7-7dc1-555f-bdf1-53ae96f0f92e
-- title:
--   P2 M Ground Theory Heights  Theta distrib Haar Char linear Equiv e542fde8ac05: P2 M Ground Theory Heights  Theta distrib Haar Char linear Equiv e542fde8ac05
-- statement:
--   The P2 M Ground Theory Heights  Theta distrib Haar Char linear Equiv e542fde8ac05 construction uses the P2 M Ground Theory Heights  Theta distrib Haar Char linear Equiv e542fde8ac05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean#L25-L27

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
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
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}

theorem P2M_GroundTheory_Heights__Theta_distribHaarChar_linearEquiv_e542fde8ac05 (L : (ι → F) ≃ₗ[F] (ι → F)) :
    distribHaarChar (ι → F) L = modulus (LinearEquiv.det L : F) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«distribHaarChar_linearEquiv» := P2M_GroundTheory_Heights__Theta_distribHaarChar_linearEquiv_e542fde8ac05
