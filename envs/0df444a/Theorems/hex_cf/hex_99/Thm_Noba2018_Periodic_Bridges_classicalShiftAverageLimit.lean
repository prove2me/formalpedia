-- Prove2me | Theorems.hex_cf.hex_99.Thm_Noba2018_Periodic_Bridges_classicalShiftAverageLimit
-- name    : Noba2018.Periodic.Bridges.classicalShiftAverageLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:13.455793+00:00
-- url     : https://prove2.me/theorems/cf9982bf-4282-51a0-9720-6fada70084ae
-- title:
--   classicalShiftAverageLimit
-- statement:
--   Pass the exact bounded classical estimate through the smooth right regularization and cofinal stopping limits, without first moments or a Standing hypothesis.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false


/-- Smooth right shifts approach the actual zero-extended classical value
even at reserve zero. The same monotone sandwich gives a deterministic
envelope when the unshifted reserve is bounded only from above. -/

theorem Noba2018.Periodic.Bridges.classicalShiftAverageLimit (f : ℝ → ℝ) (hfM : Monotone f) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0))
    (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (he : Tendsto ε atTop (𝓝 0))
    (μ : ℕ → Measure ℝ) (hprob : ∀ m, IsProbabilityMeasure (μ m))
    (hz : ∀ m, ∀ᵐ s ∂μ m, s ∈ Icc (ε m) (2*ε m))
    (g : ℕ → ℝ → ℝ) (hg : ∀ m t, g m t = ∫ s, f (t+s) ∂(μ m))
    (hi : ∀ m t, Integrable (fun s => f (t+s)) (μ m)) :
    (∀ m x, f x ≤ g m (x+ε m) ∧ g m (x+ε m) ≤ f (x+3*ε m)) ∧
      ∀ x, Tendsto (fun m => g m (x+ε m)) atTop (𝓝 (f x)) := by sorry
