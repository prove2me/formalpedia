-- Prove2me | Theorems.hex_6f.hex_1c.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalIntegratedLimit
-- name    : Renaud2019.Parisian.Bridges.slidingChronologicalIntegratedLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:44:45.071143+00:00
-- url     : https://prove2.me/theorems/6f1cde0c-738a-5073-bc22-6aea9088bdd6
-- title:
--   Sliding chronological integrated limit
-- statement:
--   The sliding chronological integrated limit step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_3c.hex_53.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalMaskedLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.slidingChronologicalIntegratedLimit (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d B R : ℝ → ℝ) (hmX : Measurable X) (hmD : Measurable D)
    (hmR : Measurable R) (hd : Continuous d) (hB : Continuous B)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M) (hBb : ∀ y, ‖B y‖ ≤ 1)
    (x T : ℝ) (hT : 0 < T)
    (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → b ∈ S → a ∈ S) (hmS : MeasurableSet S)
    (hSL : MeasurableSet {t : ℝ | ∀ s<t, s ∈ S})
    (hX : ∀ t ∈ Ioc (0:ℝ) T, ContinuousWithinAt X (Ici t) t)
    (hDl : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[>] t) (𝓝 (R t)))
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ t, (∫ v in Ioo (0:ℝ) 1, ∫ u in Ioo (0:ℝ) 1,
      let s := t-v*h n
      if s ∈ Ioo (0:ℝ) T ∧ s ∈ S then B s*d (x + X (t+(1-v)*h n) -
        ((1-u)*D s+u*D (t+(1-v)*h n))) else 0) ∂μ) atTop
      (𝓝 (∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*D t+u*R t))) else 0) ∂μ)) := by sorry
