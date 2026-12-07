-- Prove2me | Theorems.hex_63.hex_8c.Thm_Kyprianou_Ch10_Bridges_originalBoundedSupremumScaleCounterexample
-- name    : Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:50:09.63262+00:00
-- url     : https://prove2.me/theorems/638c15b7-654b-5159-8545-afdd5268c555
-- title:
--   A singleton edit refutes the original Chapter 10 bounded-supremum presentation
-- statement:
--   For deterministic populations x exp(−t), the constant scale has the correct Laplace transform. Raising the value at one preserves that transform but changes the proposed ratio for initial mass one and barrier two. Applying the claimed equality to both representatives gives a contradiction.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows)

theorem Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 := by sorry
