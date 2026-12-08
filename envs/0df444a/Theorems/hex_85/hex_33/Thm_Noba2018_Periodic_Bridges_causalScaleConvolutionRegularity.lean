-- Prove2me | Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
-- name    : Noba2018.Periodic.Bridges.causalScaleConvolutionRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:36:29.104214+00:00
-- url     : https://prove2.me/theorems/85331790-10d3-56d1-865d-a6efe1ff2442
-- title:
--   Regularity of the Centered Scale Convolution
-- statement:
--   The scale primitive vanishes to the left; dominated differentiation and the continuous moving convolution supply the first jet and positive-side C² regularity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d7.hex_b2.Thm_Noba2018_Periodic_Bridges_causalConvolutionFirstDerivative
import Theorems.hex_5a.hex_83.Thm_Noba2018_Periodic_Bridges_causalConvolutionSmoothPositive
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalScaleConvolutionRegularity (V ρ ρ' : ℝ → ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hVn : ∀ t ≥ 0, 0 ≤ V t)
    (hVm : MonotoneOn V (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0)) :
    let U := Wbar V
    let C (s : ℝ) := ∫ u in Ioo (0:ℝ) s, ρ u*U (s-u)
    Continuous C ∧ (∀ t ≤ 0, C t = 0) ∧
    (∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t) ∧
    ContDiffOn ℝ 2 C (Ioi 0) := by sorry
