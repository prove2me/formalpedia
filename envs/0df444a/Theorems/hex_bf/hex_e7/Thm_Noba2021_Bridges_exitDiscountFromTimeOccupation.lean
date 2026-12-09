-- Prove2me | Theorems.hex_bf.hex_e7.Thm_Noba2021_Bridges_exitDiscountFromTimeOccupation
-- name    : Noba2021.Bridges.exitDiscountFromTimeOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:41:19.15283+00:00
-- url     : https://prove2.me/theorems/bfe73174-5eac-5425-838a-147a58c8348e
-- title:
--   Discount at exit equals one minus discounted occupation of time before exit
-- statement:
--   Integrate the exponential on the finite interval up to exit or over the entire half-line if exit never occurs.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exitDiscountFromTimeOccupation (q : ℝ) (hq : 0<q) (T : WithTop ℝ≥0) :
    disc q T=1-q*(∫ t in {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0)<T},
      Real.exp (-q*t) ∂(volume : Measure ℝ)) := by sorry
