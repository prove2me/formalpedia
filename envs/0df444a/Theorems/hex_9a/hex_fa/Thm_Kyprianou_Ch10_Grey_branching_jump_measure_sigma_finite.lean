-- Prove2me | Theorems.hex_9a.hex_fa.Thm_Kyprianou_Ch10_Grey_branching_jump_measure_sigma_finite
-- name    : Kyprianou.Ch10.Grey.branching_jump_measure_sigma_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:53:25.77702+00:00
-- url     : https://prove2.me/theorems/9afa2c5d-b469-5c14-adf0-3571a7046f87
-- title:
--   The branching Lévy measure is sigma finite
-- statement:
--   Use positive level sets of the second-order truncation and its finite integral. Include the zero singleton, which has no mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_jump_measure_sigma_finite (T : Mechanism.Parameters) : SigmaFinite T.jumps := by sorry
