-- Prove2me | Theorems.hex_7a.hex_14.Thm_Kyprianou_Ch07_Bridges_uniformLargeTimeMeshImpliesFiniteIntegral
-- name    : Kyprianou.Ch07.Bridges.uniformLargeTimeMeshImpliesFiniteIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:33:14.130165+00:00
-- url     : https://prove2.me/theorems/7a140014-54ae-48b0-9d2a-06ee95e38597
-- title:
--   Uniform harmonic mesh bound implies finite large-time reciprocal integral
-- statement:
--   Use the Chapter 6 lower kernel bound a/(2t) on t≥2a and the assumed uniform harmonic-series bound on the mesh interval to obtain finite integral on [2a,∞). The omitted interval (1,2a] has finite length and reciprocal integrand bounded by one.
-- source:
--   Kyprianou (2006), Theorem 7.1; large-time mesh averaging.

import Theorems.hex_1d.hex_cb.Thm_Kyprianou_Ch06_spitzerMeshAveragingKernelBounds
import Theorems.hex_a3.hex_34.Thm_Kyprianou_Ch06_spitzerMeshAverageIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.uniformLargeTimeMeshImpliesFiniteIntegral (f : Real → ENNReal) (hf : Measurable f) (hf1 : ∀ t, f t ≤ 1)
    (a : Real) (ha : 1 < a) (C : ENNReal) (hC : C < ⊤)
    (hBound : ∀ h ∈ Set.Icc a (2*a), (∑' n : Nat,
      ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)) ≤ C) :
    (∫⁻ t in Set.Ioi (1:Real), ENNReal.ofReal (1/t)*f t) < ⊤ := by
  sorry
