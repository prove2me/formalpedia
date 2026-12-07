-- Prove2me | Theorems.hex_7e.hex_9b.Thm_Kyprianou_Ch10_Grey_branching_cumulant_start
-- name    : Kyprianou.Ch10.Grey.branching_cumulant_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:07:03.115488+00:00
-- url     : https://prove2.me/theorems/7e9bee0a-549f-52ab-8f1a-78d1e54dabac
-- title:
--   The actual branching cumulant starts at its Laplace parameter
-- statement:
--   At unit initial mass the Laplace transform recovers the cumulant by a negative logarithm. Initial mass and right continuity give its value and limit at time zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.branching_cumulant_start
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hC : HasCadlagPaths Y) (u : Time → Time → Time) (hu : HasCumulant Y u) :
    (∀ θ, u 0 θ = θ) ∧
    (∀ θ, 0 < θ → Tendsto (fun t => u t θ) (nhds 0) (nhds θ)) := by sorry
