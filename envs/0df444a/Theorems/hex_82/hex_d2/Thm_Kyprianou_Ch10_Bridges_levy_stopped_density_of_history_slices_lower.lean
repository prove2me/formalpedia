-- Prove2me | Theorems.hex_82.hex_d2.Thm_Kyprianou_Ch10_Bridges_levy_stopped_density_of_history_slices_lower
-- name    : Kyprianou.Ch10.Bridges.levy_stopped_density_of_history_slices_lower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:40:49.889433+00:00
-- url     : https://prove2.me/theorems/82d2d74f-b5f7-5f5d-b3f3-762e77d07adf
-- title:
--   Finite-history conditioning bounds integrals of a stopped Lévy density
-- statement:
--   Sum the exact finite-history density over disjoint clock slices and apply Fatou to their right limits.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem Kyprianou.Ch10.Bridges.levy_stopped_density_of_history_slices_lower
    {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : Time) (Q : Measure Ω) (A : Set Ω)
    (σ : Ω → Time) (s : ℕ → ℕ → Time) (k : ℕ → Ω → ℕ)
    (hs : ∀ n j, 0 < s n j)
    (hHist : ∀ n j, MeasurableSet[levyNaturalPast X (s n j)]
      (A ∩ {w | k n w = j}))
    (hD : ∀ (t : Time) (E : Set Ω), 0 < t → MeasurableSet[levyNaturalPast X t] E →
      Q E = ∫⁻ w in E, levyDensity X x t w ∂X.law (x : ℝ))
    (hm : ∀ j : Time, Measurable (levyDensity X x j))
    (hk : ∀ᵐ w ∂(X.law (x : ℝ)).restrict A,
      (∀ n, σ w ≤ s n (k n w)) ∧ Tendsto (fun n => s n (k n w)) atTop (nhds (σ w))) :
    (∫⁻ w in A, levyDensity X x (σ w) w ∂X.law (x : ℝ)) ≤ Q A := by sorry
