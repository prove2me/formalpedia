-- Prove2me | Theorems.hex_8c.hex_60.Thm_Noba2021_Bridges_smoothedLedgerPassesToOriginal
-- name    : Noba2021.Bridges.smoothedLedgerPassesToOriginal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:25.938729+00:00
-- url     : https://prove2.me/theorems/8c60dcaf-2111-5b8b-8b73-8a004a25916d
-- title:
--   Finite controlled ledger survives removal of one-sided smoothing
-- statement:
--   Pass the payoff, generator occupation, and vanishing cash corrections through the exact finite-horizon identity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.smoothedLedgerPassesToOriginal (A Z L R β J : ℝ)
    (Aε Zε Jε Cε : ℝ → ℝ)
    (hA : Tendsto Aε (𝓝[>] (0:ℝ)) (𝓝 A))
    (hZ : Tendsto Zε (𝓝[>] (0:ℝ)) (𝓝 Z))
    (hJ : Tendsto Jε (𝓝[>] (0:ℝ)) (𝓝 J))
    (hC : Tendsto Cε (𝓝[>] (0:ℝ)) (𝓝 0))
    (h : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      Zε ε-Aε ε+L-β*R=Jε ε+Cε ε) :
    Z-A+L-β*R=J := by sorry
