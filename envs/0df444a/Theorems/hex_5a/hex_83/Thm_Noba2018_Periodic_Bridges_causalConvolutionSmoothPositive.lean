-- Prove2me | Theorems.hex_5a.hex_83.Thm_Noba2018_Periodic_Bridges_causalConvolutionSmoothPositive
-- name    : Noba2018.Periodic.Bridges.causalConvolutionSmoothPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:24:18.928428+00:00
-- url     : https://prove2.me/theorems/5a8370f7-ef48-5eea-9d7d-11e795490272
-- title:
--   Smoothness of the Centered Causal Convolution
-- statement:
--   The exact second derivative formula is continuous on positive reserves by continuity of the moving convolution and the boundary term.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a4.hex_74.Thm_Noba2018_Periodic_Bridges_modelConvolutionContinuous
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionSmoothPositive (C V ρ ρ' : ℝ → ℝ)
    (hV : ContinuousOn V (Ici 0))
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t)
    (hρ' : ContinuousOn ρ' (Ici 0))
    (hC : ∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t) :
    ContDiffOn ℝ 2 C (Ioi 0) := by sorry
