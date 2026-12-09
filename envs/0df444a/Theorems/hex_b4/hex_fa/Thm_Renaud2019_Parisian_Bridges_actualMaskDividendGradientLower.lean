-- Prove2me | Theorems.hex_b4.hex_fa.Thm_Renaud2019_Parisian_Bridges_actualMaskDividendGradientLower
-- name    : Renaud2019.Parisian.Bridges.actualMaskDividendGradientLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:09:54.463417+00:00
-- url     : https://prove2.me/theorems/b4fa573a-a30e-5a98-916c-b4bcc8184ca5
-- title:
--   The actual masked dividend cash obeys the gradient bound
-- statement:
--   Use the funded payout and no-negative-reserve-payment constraints in the chronological bound.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Theorems.hex_d0.hex_a3.Thm_Renaud2019_Parisian_Bridges_chronologicalMeanControlsFundedCash
import Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.actualMaskDividendGradientLower {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (T C α M : ℝ) (hT : 0 ≤ T) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (d B : ℝ → ℝ) (hd : Continuous d) (hdb : ∀ y, ‖d y‖ ≤ M)
    (hmB : Measurable B) (hB : ∀ t, 0 ≤ B t ∧ B t ≤ 1)
    (hgrad : ∀ y ∈ Icc (0:ℝ) C, α ≤ d y)
    (S : ℝ → Set Ω) (hS : MeasurableSet {t : ℝ | ∀ s<t, ω ∈ S s})
    (hC : ∀ t > 0, (∀ s<t, ω ∈ S s) → riskProcess L x D t.toNNReal ω ≤ C) :
    let A := {t : ℝ | t ∈ Ioc 0 T ∧ (∀ s<t, ω ∈ S s)}
    let μ := (dividendMeasure D ω).restrict (Icc 0 (T+1))
    α*(∫ t in A, B t ∂μ) ≤
      ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+L.X t.toNNReal ω-
           ((1-u)*D t.toNNReal ω+u*rightLimit D t.toNNReal ω))) else 0) ∂μ := by sorry
