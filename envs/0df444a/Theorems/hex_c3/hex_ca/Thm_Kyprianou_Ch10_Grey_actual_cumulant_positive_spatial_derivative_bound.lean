-- Prove2me | Theorems.hex_c3.hex_ca.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_spatial_derivative_bound
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:08:41.3152+00:00
-- url     : https://prove2.me/theorems/c3ca6392-b4e6-5eb1-95af-e73c1d8c7fac
-- title:
--   A quantitative bound controls the actual branching cumulant derivative
-- statement:
--   Bound the tilted population moment by the pointwise exponential envelope and divide by the actual positive Laplace transform.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
open Kyprianou.Ch10
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (t : Time) (a : ℝ) (ha : 0 < a)
    (hmass : 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤}) :
    ∃ d > 0, HasDerivAt (fun q : ℝ => (u t q.toNNReal : ℝ)) d a ∧
      d ≤ (Real.exp (-1) / a) * Real.exp (u t a.toNNReal : ℝ) := by sorry
