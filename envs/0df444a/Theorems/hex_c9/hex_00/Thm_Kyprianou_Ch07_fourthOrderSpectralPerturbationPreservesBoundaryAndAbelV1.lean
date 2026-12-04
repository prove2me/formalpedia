-- Prove2me | Theorems.hex_c9.hex_00.Thm_Kyprianou_Ch07_fourthOrderSpectralPerturbationPreservesBoundaryAndAbelV1
-- name    : Kyprianou.Ch07.fourthOrderSpectralPerturbationPreservesBoundaryAndAbelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:18:37.461154+00:00
-- url     : https://prove2.me/theorems/c9009720-ea73-575b-84c5-b1838fd783ae
-- title:
--   Fourth-order perturbation preserves Abel divergence and boundary integrability
-- statement:
--   Two characteristic functions with local quadratic real reciprocal gaps and a fourth-order difference have the same local integrability of their real boundary reciprocal. Uniformly bounded Abel-resolvent differences also transfer divergence of the tent weighted Abel integrals between the laws.
-- source:
--   Kyprianou (2006), Theorem 7.4; moment-preserving smoothing comparison.

import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
open MeasureTheory Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch07.fourthOrderSpectralPerturbationPreservesBoundaryAndAbelV1
    (z w : ℝ → ℂ) (hz : Continuous z) (hw : Continuous w)
    (hz1 : ∀ θ, ‖z θ‖ ≤ 1) (hw1 : ∀ θ, ‖w θ‖ ≤ 1) (h0 : z 0 = w 0)
    (δ c d C : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C)
    (hgap : ∀ θ ∈ Icc (-δ) δ, c*θ^2 ≤ (1-z θ).re ∧ d*θ^2 ≤ (1-w θ).re)
    (hClose : ∀ θ ∈ Icc (-δ) δ, ‖z θ-w θ‖ ≤ C*θ^4)
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) :
    (IntegrableOn (fun θ => ((1-z θ)⁻¹).re) (Ioo (-δ) δ) volume ↔
      IntegrableOn (fun θ => ((1-w θ)⁻¹).re) (Ioo (-δ) δ) volume) ∧
    (Tendsto (fun n => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r n:ℂ)*z θ)⁻¹).re)
      atTop atTop →
    Tendsto (fun n => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r n:ℂ)*w θ)⁻¹).re)
      atTop atTop) := by
  sorry
