-- Prove2me | Theorems.hex_69.hex_7c.Thm_Kyprianou_Ch07_tentWeightedAbelResolventFromFiniteSumsV1
-- name    : Kyprianou.Ch07.tentWeightedAbelResolventFromFiniteSumsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:50:21.941935+00:00
-- url     : https://prove2.me/theorems/697c8850-21bd-5748-bae5-75843e33c030
-- title:
--   Tent weighted Abel resolvent as the limit of finite Fourier sums
-- statement:
--   On a compact symmetric frequency interval, weighting the real Abel resolvent by the triangular function and integrating gives the limit of integrals of the finite geometric series.
-- source:
--   Kyprianou (2006), Theorem 7.4; auxiliary weighted Chung–Fuchs proof.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.tentWeightedAbelResolventFromFiniteSumsV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (δ r : ℝ)
    (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr : r < 1) :
    let W (θ : ℝ) := δ - |θ|
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r^n *
      ∫ θ in Icc (-δ) δ, W θ * (charFun M θ ^ n).re) atTop
      (𝓝 (∫ θ in Icc (-δ) δ, W θ * ((1-(r:ℂ)*charFun M θ)⁻¹).re)) := by
  sorry
