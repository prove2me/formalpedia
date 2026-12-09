-- Prove2me | Theorems.hex_79.hex_ee.Thm_Noba2021_Bridges_discountedCountingLaplace
-- name    : Noba2021.Bridges.discountedCountingLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:38:18.84159+00:00
-- url     : https://prove2.me/theorems/79eec7dc-ff63-50fd-94ba-417b245efd94
-- title:
--   Laplace transform of a renewal count equals discounted arrival sum
-- statement:
--   Apply Tonelli to the indicator of each finite arrival and integrate its exponential tail.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCountingLaplace (T : ℕ → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q) :
    (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (q*Real.exp (-q*t)) *
      (∑' n, if T n ≤ (t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∂volume) =
    ∑' n, ENNReal.ofReal (disc q (T n)) := by sorry
