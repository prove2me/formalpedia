-- Prove2me | Theorems.hex_84.hex_35.Thm_Noba2021_Bridges_triplePositiveAverageLocalBound
-- name    : Noba2021.Bridges.triplePositiveAverageLocalBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:08.579745+00:00
-- url     : https://prove2.me/theorems/84354f83-bb7a-59f7-a26a-6c091a6b3c53
-- title:
--   Local boundedness preserved by three positive averages
-- statement:
--   Each positive interval average stays within a local uniform error and the three total shifts remain inside the six-mesh interval.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.triplePositiveAverageLocalBound (g : ℝ → ℝ) (x ε b C : ℝ) (hε : 0<ε) (hC : 0≤C)
    (h : ∀ y∈Icc x (x+6*ε), |g y-b|≤C)
    : let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    (∀ y∈Icc x (x+4*ε), IntervalIntegrable (fun s => g (y+s)) volume ε (2*ε)) →
    (∀ y∈Icc x (x+2*ε), IntervalIntegrable (fun s => A g (y+s)) volume ε (2*ε)) →
    IntervalIntegrable (fun s => A (A g) (x+s)) volume ε (2*ε) →
    |A (A (A g)) x-b|≤C := by sorry
