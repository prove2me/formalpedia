-- Prove2me | Theorems.hex_8c.hex_4c.Thm_LoeffenRenaud2010_Bridges_actual_affine_verification_aggregation
-- name    : LoeffenRenaud2010.Bridges.actual_affine_verification_aggregation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:30:11.458066+00:00
-- url     : https://prove2.me/theorems/8c4c1b8e-f7a4-58b9-b952-3cbfdb8a2f1b
-- title:
--   A strategy attaining the verification upper bound is optimal
-- statement:
--   The slope and origin conditions dominate immediate liquidation, while the candidate strategy attains the admissible supremum.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_verification_aggregation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q S K : ℝ) (v : ℝ → ℝ)
    (hC : ContinuousOn v (Ici 0))
    (hreg : ∀ t > 0, DifferentiableAt ℝ v t)
    (hS : S ≤ v 0) (hD : ∀ t > 0, 1 ≤ deriv v t)
    (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hadm : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.admissible X x (D x))
    (hv : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.strategyValue X q x S K (D x) = (v x : EReal))
    (hUpper : ∀ x ≥ (0 : ℝ), ∀ A : ℝ≥0 → Ω → ℝ, LoeffenRenaud2010.admissible X x A →
      LoeffenRenaud2010.strategyValue X q x S K A ≤ (v x : EReal)) :
    ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.valueFunction X q x S K = (v x : EReal) := by
  sorry
