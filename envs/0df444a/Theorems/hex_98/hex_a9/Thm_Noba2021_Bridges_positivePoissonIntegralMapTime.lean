-- Prove2me | Theorems.hex_98.hex_a9.Thm_Noba2021_Bridges_positivePoissonIntegralMapTime
-- name    : Noba2021.Bridges.positivePoissonIntegralMapTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:36.37318+00:00
-- url     : https://prove2.me/theorems/98a981fb-9007-5280-9da6-b51be10b2e25
-- title:
--   Preserve positive mark integrals under the real-time embedding
-- statement:
--   Convert the positive mark integral at each time between the simple nonnegative-time Poisson measure and its real-time image.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positivePoissonIntegralMapTime (N : Measure (ℝ≥0 × ℝ)) (t : ℝ≥0)
    (hN : N (Prod.snd ⁻¹' (Ioi (0:ℝ))ᶜ)=0) :
    let f : ℝ≥0 × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ≥0 => (x:ℝ)) id
    (∫ p in Ioc (0:ℝ) (t:ℝ) ×ˢ Ioi (0:ℝ),p.2 ∂(N.map f)) =
      ∫ p in Ioc (0:ℝ≥0) t ×ˢ (univ : Set ℝ),p.2 ∂N := by sorry
