-- Prove2me | Theorems.hex_9b.hex_8d.Thm_Renaud2019_Parisian_Bridges_positiveShiftAverageContDiff
-- name    : Renaud2019.Parisian.Bridges.positiveShiftAverageContDiff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:18:59.019591+00:00
-- url     : https://prove2.me/theorems/9b8df379-6378-5c78-bb25-1ff23fbb1389
-- title:
--   Positive one-sided averaging smooths an arbitrary locally integrable function
-- statement:
--   Rewrite the positive shift average as convolution with the reflected compactly supported smooth kernel.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Convolution Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.positiveShiftAverageContDiff (ρ g : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hρ : ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) ρ)
    (hρsupp : ∀ t ∉ Ioo (0:ℝ) ε, ρ t = 0)
    (hg : LocallyIntegrable g volume) :
    ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) (fun x => ∫ t in Ioo (0:ℝ) ε, ρ t*g (x+t)) := by sorry
