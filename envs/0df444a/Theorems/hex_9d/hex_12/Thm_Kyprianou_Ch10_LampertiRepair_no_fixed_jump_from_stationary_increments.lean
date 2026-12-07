-- Prove2me | Theorems.hex_9d.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_no_fixed_jump_from_stationary_increments
-- name    : Kyprianou.Ch10.LampertiRepair.no_fixed_jump_from_stationary_increments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:33:36.246102+00:00
-- url     : https://prove2.me/theorems/9d12854e-1092-580d-b009-42d29e3f802f
-- title:
--   A càdlàg Lévy driver has no jump at a deterministic time almost surely
-- statement:
--   Stationary increment laws and right continuity at zero imply convergence to zero in probability, identifying the actual left limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.no_fixed_jump_from_stationary_increments {D : Type*} [MeasurableSpace D]
    (P Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → D → ℝ) (hX : ∀ t, Measurable (X t))
    (hSta : ∀ (s t : ℝ≥0), s ≤ t →
      P.map (fun w => X t w - X s w) = Q.map (X (t-s)))
    (hZero : ∀ᵐ w ∂ Q, X 0 w = 0)
    (hR : ∀ w, Tendsto (fun r => X r w) (𝓝[≥] (0 : ℝ≥0)) (𝓝 (X 0 w)))
    (a : ℝ≥0) (ℓ : D → ℝ) (grid : ℕ → ℝ≥0)
    (hGrid : Tendsto grid atTop (𝓝[<] a)) (hAt : ∀ n, grid n ≤ a)
    (hLeft : ∀ᵐ w ∂ P, Tendsto (fun r => X r w) (𝓝[<] a) (𝓝 (ℓ w))) :
    ∀ᵐ w ∂ P, ℓ w = X a w := by sorry
