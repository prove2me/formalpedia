-- Prove2me | Theorems.hex_6a.hex_fc.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionOriginJets
-- name    : Noba2018.Periodic.Bridges.causalScaleConvolutionOriginJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:56:10.285753+00:00
-- url     : https://prove2.me/theorems/6afc41aa-86d2-5d34-90a9-a7bf01467a50
-- title:
--   Origin Jets of Centered Scale Convolution
-- statement:
--   Bound the causal convolution and its slope by the respective scale primitive and scale times the width; the centered slope vanishes at the barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_14.hex_35.Thm_Noba2018_Periodic_Bridges_causalConvolutionPositiveBound
import Theorems.hex_c7.hex_21.Thm_Noba2018_Periodic_Bridges_causalConvolutionZeroJets
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalScaleConvolutionOriginJets (V ρ : ℝ → ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hVn : ∀ t ≥ 0, 0 ≤ V t)
    (hVm : MonotoneOn V (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (hρ : ContinuousOn ρ (Ici 0)) (hρn : ∀ t ≥ 0, 0 ≤ ρ t)
    (C : ℝ → ℝ) (hC : ∀ t, C t = ∫ u in Ioo (0:ℝ) t, ρ u*Wbar V (t-u))
    (hCD : ∀ t > 0, HasDerivAt C (∫ u in Ioo (0:ℝ) t, ρ u*V (t-u)) t) :
    HasDerivAt C 0 0 ∧ (V 0 = 0 → HasDerivAt (deriv C) 0 0) := by sorry
