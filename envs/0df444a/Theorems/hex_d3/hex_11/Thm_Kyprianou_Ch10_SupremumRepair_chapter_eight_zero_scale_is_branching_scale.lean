-- Prove2me | Theorems.hex_d3.hex_11.Thm_Kyprianou_Ch10_SupremumRepair_chapter_eight_zero_scale_is_branching_scale
-- name    : Kyprianou.Ch10.SupremumRepair.chapter_eight_zero_scale_is_branching_scale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:21:47.807169+00:00
-- url     : https://prove2.me/theorems/d311836d-4ebf-5d7c-ba87-253a9182a25d
-- title:
--   A Chapter 8 zero-scale function satisfies the branching transform
-- statement:
--   Convexity puts every strictly positive transform parameter beyond the largest root. Pull the continuous scale back to nonnegative time and convert its integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08
open Kyprianou.Ch10.StageD (IsScaleFunction)

theorem Kyprianou.Ch10.SupremumRepair.chapter_eight_zero_scale_is_branching_scale
    (T : Mechanism.Parameters) (hk : T.killing = 0)
    (ψ V : ℝ → ℝ)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T θ.toNNReal)
    (hV : IsQScale ψ 0 V) :
    Continuous (fun t : Time => V t) ∧ IsScaleFunction T 0 (fun t : Time => V t) := by sorry
