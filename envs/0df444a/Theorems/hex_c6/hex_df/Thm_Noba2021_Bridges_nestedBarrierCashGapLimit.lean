-- Prove2me | Theorems.hex_c6.hex_df.Thm_Noba2021_Bridges_nestedBarrierCashGapLimit
-- name    : Noba2021.Bridges.nestedBarrierCashGapLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:08:21.609313+00:00
-- url     : https://prove2.me/theorems/c6df884f-b6fa-5891-b068-fffebce4f92b
-- title:
--   Pathwise cumulative gaps vanish in shrinking nested positive barrier bands
-- statement:
--   Use nested cash comparison, squeeze their difference by the reserve gap, and use mutually singular Stieltjes domination.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
import Theorems.hex_dc.hex_9d.Thm_Noba2021_Bridges_pathMeasureDominatedByCumulativeIncrements
import Theorems.hex_33.hex_77.Thm_Noba2021_Bridges_cashGapConvergenceFromSingularity
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.nestedBarrierCashGapLimit {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (x : ℝ) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (hma : Monotone a) (hmb : Antitone b)
    (hgap : Tendsto (fun n => b n-a n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => (barrier M (a n) x).L t ω-(barrier M (b n) x).L t ω) atTop (𝓝 0) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω-(barrier M (b n) x).R t ω) atTop (𝓝 0) := by sorry
