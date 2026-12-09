-- Prove2me | Theorems.hex_c6.hex_27.Thm_Noba2021_Bridges_cashSlopeThresholdMaximum
-- name    : Noba2021.Bridges.cashSlopeThresholdMaximum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:46:32.250982+00:00
-- url     : https://prove2.me/theorems/c6272f3b-9dab-5af4-b151-60e5a2a9a621
-- title:
--   Right slope sign change gives a global cash maximum
-- statement:
--   Compare on positive intervals below and above the threshold, then extend to the threshold by continuity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_bd.hex_91.Thm_Noba2021_Bridges_nonpositiveRightCashSlope
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashSlopeThresholdMaximum (f d : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ContinuousOn f (Ioi 0))
    (hD : ∀ t > 0, Tendsto (fun ε : ℝ => (f (t+ε)-f t)/ε) (𝓝[>] 0) (𝓝 (d t)))
    (hlo : ∀ t > 0, t < c → 0 ≤ d t)
    (hhi : ∀ t > c, d t ≤ 0)
    (h0 : c = 0 → ContinuousWithinAt f (Ioi 0) 0) :
    ∀ x > 0, f x ≤ f c := by sorry
