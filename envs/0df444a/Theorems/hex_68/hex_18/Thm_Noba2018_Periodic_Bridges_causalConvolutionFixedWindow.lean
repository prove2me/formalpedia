-- Prove2me | Theorems.hex_68.hex_18.Thm_Noba2018_Periodic_Bridges_causalConvolutionFixedWindow
-- name    : Noba2018.Periodic.Bridges.causalConvolutionFixedWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:18.488687+00:00
-- url     : https://prove2.me/theorems/68186ff6-0f83-5ac5-87c7-c6bb6c9f821a
-- title:
--   Fixed Window for Negative Shifts of a Causal Convolution
-- statement:
--   The primitive vanishes on nonpositive arguments, allowing the full generator jump integral to use the same finite convolution window after any negative shift.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionFixedWindow (U ρ : ℝ → ℝ) (s : ℝ)
    (hU : Continuous U) (hZero : ∀ t ≤ 0, U t = 0)
    (hρ : ContinuousOn ρ (Ici 0)) (hs : 0 < s) :
    ∀ y ≤ 0,
      IntegrableOn (fun u => ρ u*U (s+y-u)) (Ioo 0 s) ∧
      (∫ u in Ioo (0:ℝ) (s+y), ρ u*U (s+y-u)) =
        ∫ u in Ioo (0:ℝ) s, ρ u*U (s+y-u) := by sorry
