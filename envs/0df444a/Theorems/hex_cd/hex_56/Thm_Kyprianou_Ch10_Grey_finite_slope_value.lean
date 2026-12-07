-- Prove2me | Theorems.hex_cd.hex_56.Thm_Kyprianou_Ch10_Grey_finite_slope_value
-- name    : Kyprianou.Ch10.Grey.finite_slope_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:34:16.125739+00:00
-- url     : https://prove2.me/theorems/cd565884-4046-53da-893e-3c9200a20fad
-- title:
--   The finite origin slope is the drift contribution minus the large-jump mean
-- statement:
--   Split the origin secant at jump size one. Dominated convergence for the large jumps and vanishing compensated small-jump terms identify the slope.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.finite_slope_value (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) :
    ρ = -T.drift - (∫ z in Ici (1 : Time), (z : ℝ) ∂T.jumps) := by sorry
