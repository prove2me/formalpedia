-- Prove2me | Theorems.hex_5a.hex_fe.Thm_Noba2018_Periodic_oneSignMixtureBound
-- name    : Noba2018.Periodic.oneSignMixtureBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:15.95675+00:00
-- url     : https://prove2.me/theorems/5afe756c-8814-51bb-9fc5-6fa64a960c6d
-- title:
--   one Sign Mixture Bound
-- statement:
--   one Sign Mixture Bound for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.oneSignMixtureBound (μ : Measure ℝ) (G : ℝ → ℝ) (b x a : ℝ) (hbx : b ≤ x)
    (hleft : ∀ t, 0 < t → t < a → G t ≤ 0)
    (hright : ∀ t, 0 < t → a < t → 0 ≤ G t)
    (hIb : IntegrableOn (fun t => Real.exp (-t*b)*G t) (Ioi 0) μ)
    (hIx : IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ) ≤
      Real.exp (-a*(x-b))*(∫ t in Ioi (0 : ℝ), Real.exp (-t*b)*G t ∂μ) := by sorry
