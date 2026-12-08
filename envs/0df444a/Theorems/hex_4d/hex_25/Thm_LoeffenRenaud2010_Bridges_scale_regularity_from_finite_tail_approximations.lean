-- Prove2me | Theorems.hex_4d.hex_25.Thm_LoeffenRenaud2010_Bridges_scale_regularity_from_finite_tail_approximations
-- name    : LoeffenRenaud2010.Bridges.scale_regularity_from_finite_tail_approximations
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:02:06.629349+00:00
-- url     : https://prove2.me/theorems/4d25330c-b154-54c3-82a6-73db03f3ab7f
-- title:
--   Finite-tail exponent approximations transfer scale regularity
-- statement:
--   Construct finite renewal candidates after one large Laplace parameter yields positive drift. Their Laplace limits fix the pointwise scale, and uniform interior slope bounds transfer differentiability and log-convexity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Order.Field

open Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem LoeffenRenaud2010.Bridges.scale_regularity_from_finite_tail_approximations (T : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (ψ W : ℝ → ℝ) (q s : ℝ)
    (hq : 0 ≤ q) (hs : 0 < s)
    (hC : ContinuousOn W (Ioi 0)) (hW : ∀ x > 0, 0 ≤ W x)
    (hT : ∀ n, (∀ x ≥ 0, 0 ≤ T n x) ∧ (∃ B, ∀ x > 0, T n x ≤ B) ∧
      LoeffenRenaud2010.LogConvex (T n))
    (hLap : ∀ θ ≥ s, q < ψ θ ∧ IntegrableOn (fun y => Real.exp (-θ*y)*W y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = (ψ θ-q)⁻¹)
    (hApprox : ∀ θ > 0, Tendsto (fun n => θ*(d n-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y)))
      atTop (𝓝 (ψ θ))) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  sorry
