-- Prove2me | Theorems.hex_d5.hex_82.Thm_Noba2018_Periodic_compactInverseMoment
-- name    : Noba2018.Periodic.compactInverseMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:56:58.274069+00:00
-- url     : https://prove2.me/theorems/d582d25b-423f-5735-9c6a-b837c20747c7
-- title:
--   Inverse moment from positive Stieltjes masses
-- statement:
--   Recover the reciprocal moment by monotone convergence at zero Stieltjes parameter, without assuming reciprocal integrability.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The inverse moment of the positive-frequency scale measure is recovered
by genuine monotone convergence at zero Stieltjes parameter. -/

theorem Noba2018.Periodic.compactInverseMoment (μ : Measure ℝ) [IsFiniteMeasure μ]
    (R : ℝ → ℝ) (a l : ℝ) (ha : 0 < a)
    (hlim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 l))
    (hR : ∀ s > 0, s ≠ a → (R s-R a)/(s-a) = -(∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ)) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = (l-R a)/a := by sorry
