-- Prove2me | Theorems.hex_a8.hex_d3.Thm_Kyprianou_Ch10_Grey_nonnegative_laplace_deterministic_lower_bound
-- name    : Kyprianou.Ch10.Grey.nonnegative_laplace_deterministic_lower_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:17:09.754627+00:00
-- url     : https://prove2.me/theorems/a8d3e9fc-10fd-59d2-9dad-6cbfce683543
-- title:
--   An exponential Laplace upper bound forces a deterministic floor
-- statement:
--   Below any smaller rational threshold, the Chernoff estimate tends to zero; countably many rational tests give the whole floor.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.nonnegative_laplace_deterministic_lower_bound (P : Measure Mass) (a : Time)
    (hL : ∀ q : Time, (∫⁻ z, expNegMass q z ∂P) ≤ ENNReal.ofReal (Real.exp (-((q : ℝ)*(a : ℝ))))) :
    ∀ᵐ z ∂P, (a : Mass) ≤ z := by sorry
