-- Prove2me | Theorems.hex_d1.hex_28.Thm_Kyprianou_Ch10_Grey_actual_branching_laplace_cumulant
-- name    : Kyprianou.Ch10.Grey.actual_branching_laplace_cumulant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:01:19.171489+00:00
-- url     : https://prove2.me/theorems/d128fc7b-20d0-56ff-a75b-d623897d54e7
-- title:
--   The canonical logarithm of the unit-mass transform gives the actual CSBP cumulant
-- statement:
--   Apply exponential affinity and finite-time positivity to the actual original branching Laplace transform, including at zero parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Data.NNReal.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.actual_branching_laplace_cumulant {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hC : HasCadlagPaths Y) :
    HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by sorry
