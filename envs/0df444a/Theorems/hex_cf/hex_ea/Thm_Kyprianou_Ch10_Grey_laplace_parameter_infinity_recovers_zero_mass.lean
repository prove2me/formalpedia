-- Prove2me | Theorems.hex_cf.hex_ea.Thm_Kyprianou_Ch10_Grey_laplace_parameter_infinity_recovers_zero_mass
-- name    : Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:30:06.234549+00:00
-- url     : https://prove2.me/theorems/cfeaaee2-33ef-5359-a946-6b737199e29f
-- title:
--   Large Laplace parameter recovers zero population mass
-- statement:
--   Apply bounded convergence to the actual extended-state Laplace kernel, which converges to the indicator of zero population and is identically zero on the explosion state.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.laplace_parameter_infinity_recovers_zero_mass {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (x t : Time) :
    Tendsto (laplace Y x t) atTop (nhds (Y.law x {w | Y.process t w = 0})) := by sorry
