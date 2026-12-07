-- Prove2me | Theorems.hex_84.hex_76.Thm_Kyprianou_Ch10_Grey_actual_cumulant_concave
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_concave
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:10:55.23401+00:00
-- url     : https://prove2.me/theorems/8476abe4-141c-5861-91ef-dbd4a2d38a9b
-- title:
--   The actual branching cumulant is concave in its Laplace parameter
-- statement:
--   Under the law restricted to finite population, each exponential normalized by its actual Laplace transform has integral one. Convexity of the exponential bounds the combined normalized integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
set_option autoImplicit false
open Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.actual_cumulant_concave
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u) (t : Time) :
    ConcaveOn ℝ (Ici 0) (fun q : ℝ => (u t q.toNNReal : ℝ)) := by sorry
