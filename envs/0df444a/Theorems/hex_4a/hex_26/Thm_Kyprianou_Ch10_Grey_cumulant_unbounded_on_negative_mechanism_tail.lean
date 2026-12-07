-- Prove2me | Theorems.hex_4a.hex_26.Thm_Kyprianou_Ch10_Grey_cumulant_unbounded_on_negative_mechanism_tail
-- name    : Kyprianou.Ch10.Grey.cumulant_unbounded_on_negative_mechanism_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:52:26.456297+00:00
-- url     : https://prove2.me/theorems/4a268105-b023-5513-ab48-82b43527eecc
-- title:
--   Negative mechanism tails keep the cumulant unbounded in its initial parameter
-- statement:
--   Once the mechanism is negative, the time derivative of the actual cumulant is nonnegative on every sufficiently high strip. A trajectory starting above the strip cannot move through it downwards.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.cumulant_unbounded_on_negative_mechanism_tail (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hneg : Kyprianou.Ch10.StageD.EventuallyNegative T)
    (t : Time) : Tendsto (u (t : ℝ)) atTop atTop := by sorry
