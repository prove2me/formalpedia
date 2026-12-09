-- Prove2me | Theorems.hex_4c.hex_73.Thm_Noba2021_Bridges_controlledLedgerLimitIdentity
-- name    : Noba2021.Bridges.controlledLedgerLimitIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:30:55.020259+00:00
-- url     : https://prove2.me/theorems/4c7384e7-fd89-5eda-8cdf-a0d946e9ece3
-- title:
--   Limit of a finite discounted approximate cash ledger
-- statement:
--   A convergent grid occupation and vanishing approximation error yield the exact limiting balance.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.controlledLedgerLimitIdentity (A Z β : ℝ) (L R J C E : ℕ → ℝ)
    (l r j c : ℝ)
    (hL : Tendsto L atTop (𝓝 l)) (hR : Tendsto R atTop (𝓝 r))
    (hJ : Tendsto J atTop (𝓝 j)) (hC : Tendsto C atTop (𝓝 c))
    (hE : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |Z-A+L n-β*R n-J n-C n|≤E n) :
    Z-A+l-β*r=j+c := by sorry
