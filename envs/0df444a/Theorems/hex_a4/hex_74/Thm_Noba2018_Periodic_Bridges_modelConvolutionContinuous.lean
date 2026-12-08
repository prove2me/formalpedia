-- Prove2me | Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
-- name    : Noba2018.Periodic.Bridges.modelConvolutionContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:53.575917+00:00
-- url     : https://prove2.me/theorems/a474336e-f5e8-5043-8ada-d0736e6a0c9a
-- title:
--   Joint parameter continuity of the causal convolution
-- statement:
--   Clamp both integrands away from the unused domain and use the theorem for a continuous parameter integral with a moving endpoint.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.modelConvolutionContinuous (V f : ℝ → ℝ) (b : ℝ)
    (hV : ContinuousOn V (Ici 0)) (hf : ContinuousOn f (Ici b)) :
    Continuous (Noba2018.Periodic.convolution f V b) := by sorry
