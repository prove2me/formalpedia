-- Prove2me | Theorems.hex_c4.hex_97.Thm_Renaud2019_Parisian_Bridges_actualMaskedSmoothFiniteBudget
-- name    : Renaud2019.Parisian.Bridges.actualMaskedSmoothFiniteBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:59.901882+00:00
-- url     : https://prove2.me/theorems/c4976d82-a454-5244-9e76-c69811a1ef43
-- title:
--   A smooth supercandidate bounds masked cash including the initial atom
-- statement:
--   Combine the actual stopped-band budget with the funded initial atom and the exact nonnegative cash integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.actualMaskedSmoothFiniteBudget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x p q T R A α : ℝ) (hD : IsParisianPolicy L x D)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 0 < T) (hR : |x| < R) (hRA : R ≤ A)
    (hα : 0 < α) (hDi : Integrable (D (T+1).toNNReal) P)
    (hDi₂ : Integrable (D (T+1+1).toNNReal) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfB : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hleft : ∀ y ≤ -A, f y = 0) (hright : ∀ y ≥ A, f y = 0)
    (hHJB : ∀ y ∈ Icc (-R) R, L.generator f y ≤ (q+(if y < 0 then p else 0))*f y)
    (hGrad : ∀ y ∈ Icc (0:ℝ) R, α ≤ deriv f y)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖deriv f y‖ ≤ M)
    (hLip : ∀ u v, |f u-f v| ≤ M*|u-v|) :
    let U := riskProcess L x D
    let B (s : ℝ) (ω : Ω) := Real.exp (-q*(max 0 s)-p*(negativeOccupation U s.toNNReal ω).toReal)
    let S (s : ℝ) : Set Ω := {ω | U s.toNNReal ω ∈ Icc (-R) R ∧
        ∀ a : ℚ, (a : ℝ).toNNReal ≤ s.toNNReal → U (a : ℝ).toNNReal ω ∈ Icc (-R) R}
    let C (ω : Ω) := {(0:ℝ)} ∪ {t : ℝ | t ∈ Ioc 0 T ∧ ∀ s<t, ω ∈ S s}
    (∫⁻ ω, ∫⁻ t in C ω, ENNReal.ofReal (B t ω) ∂dividendMeasure D ω ∂P) ≤
      ENNReal.ofReal (f x/α) := by sorry
