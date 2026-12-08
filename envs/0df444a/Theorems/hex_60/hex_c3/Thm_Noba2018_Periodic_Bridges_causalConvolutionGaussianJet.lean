-- Prove2me | Theorems.hex_60.hex_c3.Thm_Noba2018_Periodic_Bridges_causalConvolutionGaussianJet
-- name    : Noba2018.Periodic.Bridges.causalConvolutionGaussianJet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:00:39.603427+00:00
-- url     : https://prove2.me/theorems/60c3bb07-73e4-5a47-b665-ac24705f3082
-- title:
--   Gaussian Jet of the Centered Causal Convolution
-- statement:
--   When the Gaussian coefficient is nonzero, integrate by parts using the exact vanishing scale at the origin. Otherwise the weighted identity is automatic.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_dc.hex_2a.Thm_Noba2018_Periodic_Bridges_causalConvolutionIntegrationByParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionGaussianJet (C V V' ρ ρ' : ℝ → ℝ) (s k : ℝ) (hs : 0 < s)
    (hDiff : HasDerivAt (deriv C)
      (V s * ρ 0 + ∫ z in (0:ℝ)..s, V z * ρ' (s-z)) s)
    (hData : k ≠ 0 → V 0 = 0 ∧ ContinuousOn V (Icc 0 s) ∧
      (∀ t ∈ Ioo (0:ℝ) s, HasDerivAt V (V' t) t) ∧
      IntervalIntegrable V' volume 0 s ∧ ContinuousOn ρ (Icc 0 s) ∧
      (∀ t ∈ Ioo (0:ℝ) s, HasDerivAt ρ (ρ' t) t) ∧ ContinuousOn ρ' (Icc 0 s)) :
    k * iteratedDeriv 2 C s = ∫ u in Ioo (0:ℝ) s, ρ u * (k * V' (s-u)) := by sorry
