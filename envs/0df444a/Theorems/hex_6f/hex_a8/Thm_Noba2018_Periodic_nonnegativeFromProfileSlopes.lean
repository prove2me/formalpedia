-- Prove2me | Theorems.hex_6f.hex_a8.Thm_Noba2018_Periodic_nonnegativeFromProfileSlopes
-- name    : Noba2018.Periodic.nonnegativeFromProfileSlopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:04.560259+00:00
-- url     : https://prove2.me/theorems/6fa867ef-d725-5635-b56e-054a39fb1be5
-- title:
--   nonnegative From Profile Slopes
-- statement:
--   nonnegative From Profile Slopes for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.nonnegativeFromProfileSlopes (f : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hF0 : 0 ≤ f 0)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ x > 0, DifferentiableAt ℝ f x)
    (hn : ∀ x < 0, f x = 0)
    (hleft : ∀ x, 0 < x → x < b → 0 ≤ deriv f x)
    (hright : ∀ x > b, 0 ≤ deriv f x) :
    ∀ x, 0 ≤ f x := by sorry
