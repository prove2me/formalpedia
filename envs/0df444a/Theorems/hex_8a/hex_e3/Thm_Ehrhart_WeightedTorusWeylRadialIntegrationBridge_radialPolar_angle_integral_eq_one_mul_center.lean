-- Prove2me | Theorems.hex_8a.hex_e3.Thm_Ehrhart_WeightedTorusWeylRadialIntegrationBridge_radialPolar_angle_integral_eq_one_mul_center
-- name    : Ehrhart.WeightedTorusWeylRadialIntegrationBridge.radialPolar_angle_integral_eq_one_mul_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:53.846488+00:00
-- url     : https://prove2.me/theorems/8ae34e75-7690-461d-a10a-1fa48378e02a
-- title:
--   Ehrhart.WeightedTorusWeylRadialIntegrationBridge.radialPolar_angle_integral_eq_one_mul_center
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
open Ehrhart.WeightedTorusWeylRadialIntegrationBridge
open Set MeasureTheory Filter Complex
open scoped BigOperators ContDiff Convolution ENNReal Topology
open WeightedTorusWeylRepresentativeBridge

theorem Ehrhart.WeightedTorusWeylRadialIntegrationBridge.radialPolar_angle_integral_eq_one_mul_center
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) (r : ℝ) :
    (∫ θ : ℝ in Set.Ioo (-Real.pi) Real.pi,
      radialPolarIntegrand f c (r, θ)) =
      (∫ θ : ℝ in Set.Ioo (-Real.pi) Real.pi,
        radialPolarIntegrand (fun _ : ℂ => (1 : ℂ)) 0 (r, θ)) *
          f c := by sorry
