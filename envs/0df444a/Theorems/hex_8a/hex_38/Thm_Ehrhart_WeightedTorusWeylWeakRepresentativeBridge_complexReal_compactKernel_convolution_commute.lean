-- Prove2me | Theorems.hex_8a.hex_38.Thm_Ehrhart_WeightedTorusWeylWeakRepresentativeBridge_complexReal_compactKernel_convolution_commute
-- name    : Ehrhart.WeightedTorusWeylWeakRepresentativeBridge.complexReal_compactKernel_convolution_commute
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:55.424275+00:00
-- url     : https://prove2.me/theorems/8a38016d-4c46-45cf-bc3a-5ff22664da8d
-- title:
--   Ehrhart.WeightedTorusWeylWeakRepresentativeBridge.complexReal_compactKernel_convolution_commute
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.WeightedTorusWeylWeakRepresentativeBridge
open Set Function MeasureTheory Filter
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace Topology
open WeightedBrascampSaturation DolbeaultRegularity ComplexKillingSaturationBridge
open DolbeaultGraphDistributionBridge WeightedTorusDistributionBridge
open WeightedTorusClosedGraphWeakBridge WeightedTorusWeylRepresentativeBridge
open WeightedTorusWeylRadialIntegrationBridge

theorem Ehrhart.WeightedTorusWeylWeakRepresentativeBridge.complexReal_compactKernel_convolution_commute {n : ℕ}
    {g : TorusCharacters.LogSpace n → ℂ}
    (hg : LocallyIntegrable g
      (volume : Measure (TorusCharacters.LogSpace n)))
    {κ η : TorusCharacters.LogSpace n → ℝ}
    (hκcont : Continuous κ) (hκcompact : HasCompactSupport κ)
    (hηcont : Continuous η) (hηcompact : HasCompactSupport η)
    (z : TorusCharacters.LogSpace n) :
    ((g ⋆[complexRealMultiplication,
        (volume : Measure (TorusCharacters.LogSpace n))] κ)
      ⋆[complexRealMultiplication,
        (volume : Measure (TorusCharacters.LogSpace n))] η) z =
      ((g ⋆[complexRealMultiplication,
        (volume : Measure (TorusCharacters.LogSpace n))] η)
      ⋆[complexRealMultiplication,
        (volume : Measure (TorusCharacters.LogSpace n))] κ) z := by sorry
