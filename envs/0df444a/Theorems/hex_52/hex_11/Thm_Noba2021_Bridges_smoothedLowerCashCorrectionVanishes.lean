-- Prove2me | Theorems.hex_52.hex_11.Thm_Noba2021_Bridges_smoothedLowerCashCorrectionVanishes
-- name    : Noba2021.Bridges.smoothedLowerCashCorrectionVanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:29.325306+00:00
-- url     : https://prove2.me/theorems/5211c1de-2027-59cb-8a47-82188c5713ea
-- title:
--   As smoothing vanishes, the continuous or atomic lower cash correction vanishes
-- statement:
--   For a continuous contact use the derivative limit; at a jump the original lower affine branch gives an exact injection secant.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.smoothedLowerCashCorrectionVanishes (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β j : ℝ) (hj : 0≤j)
    (hAff : ∀ x ≤ 0,w x=w 0+β*x)
    (hG : ∀ x, Tendsto (fun ε => G ε x) (𝓝[>] (0:ℝ)) (𝓝 (w x)))
    (hDeriv : j=0 → Tendsto (fun ε => deriv (G ε) 0) (𝓝[>] (0:ℝ)) (𝓝 β)) :
    Tendsto (fun ε => (if j=0 then deriv (G ε) 0 else (G ε 0-G ε (-j))/j)-β)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by sorry
