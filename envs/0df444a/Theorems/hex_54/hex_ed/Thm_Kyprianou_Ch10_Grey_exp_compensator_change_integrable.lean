-- Prove2me | Theorems.hex_54.hex_ed.Thm_Kyprianou_Ch10_Grey_exp_compensator_change_integrable
-- name    : Kyprianou.Ch10.Grey.exp_compensator_change_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:44:50.850996+00:00
-- url     : https://prove2.me/theorems/54ede6c9-72d8-598f-9c2d-d33f5e852236
-- title:
--   The exponential and textbook jump compensators differ by an integrable function
-- statement:
--   Bound their difference by the truncated quadratic jump weight.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.exp_compensator_change_integrable (T : Mechanism.Parameters) :
    Integrable (fun z : Time => 1 - Real.exp (-(z:ℝ)) - (if z < 1 then (z:ℝ) else 0)) T.jumps := by sorry
