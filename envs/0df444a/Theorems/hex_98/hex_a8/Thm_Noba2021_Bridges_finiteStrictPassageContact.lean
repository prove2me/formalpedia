-- Prove2me | Theorems.hex_98.hex_a8.Thm_Noba2021_Bridges_finiteStrictPassageContact
-- name    : Noba2021.Bridges.finiteStrictPassageContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:38:25.049532+00:00
-- url     : https://prove2.me/theorems/98a85e63-792e-5c43-856b-24ecaab4bc42
-- title:
--   Finite strict upper passage contacts the closed upper region
-- statement:
--   Right continuity at the finite infimum forces the value at passage to be at least the level.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteStrictPassageContact (Y : ℝ≥0 → ℝ) (a : ℝ) (s : ℝ≥0)
    (hR : ContinuousWithinAt Y (Ici s) s)
    (hS : firstAbove (fun t (_ : Unit) => Y t) a ()=(s:WithTop ℝ≥0)) :
    a≤Y s := by sorry
