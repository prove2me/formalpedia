-- Prove2me | Theorems.hex_6a.hex_81.Thm_Kyprianou_Ch10_Grey_actual_branching_time_continuity
-- name    : Kyprianou.Ch10.Grey.actual_branching_time_continuity
-- status  : Open
-- author  : @WillR
-- created : 2026-12-06T22:41:37.322187+00:00
-- url     : https://prove2.me/theorems/6a81871d-9495-514b-aa9a-210e799d09db
-- title:
--   The actual branching cumulant is continuous in real time at each positive parameter
-- statement:
--   Use composition, continuity and monotonicity in the parameter, and the initial limit. Clamp negative real times to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.NNReal.Lemmas

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.actual_branching_time_continuity
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hC : HasCadlagPaths Y)
    (u : Time → Time → Time) (hu : HasCumulant Y u) (θ : Time) (hθ : 0 < θ) :
    Continuous (fun s : ℝ => (u s.toNNReal θ : ℝ)) := by sorry
