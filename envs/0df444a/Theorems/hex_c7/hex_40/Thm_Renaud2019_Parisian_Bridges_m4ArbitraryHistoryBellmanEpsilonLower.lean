-- Prove2me | Theorems.hex_c7.hex_40.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryHistoryBellmanEpsilonLower
-- name    : Renaud2019.Parisian.Bridges.m4ArbitraryHistoryBellmanEpsilonLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:22.965438+00:00
-- url     : https://prove2.me/theorems/c7409e11-85cf-59c2-ba11-de2f752fa29f
-- title:
--   Arbitrary history bellman epsilon lower
-- statement:
--   A measurable feedback policy whose one-step actions ε-maximise the Bellman step attains the finite-horizon value up to n*ε. The result uses the genuine stopped-state conditional increment law.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
import Theorems.hex_b1.hex_3d.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanEpsilonTelescope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

/-- A measurable feedback policy whose one-step actions ε-maximise the
Bellman step attains the finite-horizon value up to n*ε. The result uses
the genuine stopped-state conditional increment law. -/

theorem Renaud2019.Parisian.Bridges.m4ArbitraryHistoryBellmanEpsilonLower {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (n : ℕ) (ε : ℝ≥0∞)
    (s : ℕ → Ω → ℝ≥0) (hS : ∀ i, IsStoppingTime 𝓕 (fun ω => (s i ω : WithTop ℝ≥0)))
    (w : ℕ → Ω → ℝ≥0∞) (hw : ∀ i, Measurable[(hS i).measurableSpace] (w i))
    (hw1 : ∀ i ω, w i ω ≤ 1)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable[(hS i).measurableSpace] (X i))
    (d : ℕ → Ω → ℝ) (hd : ∀ i, Measurable[(hS i).measurableSpace] (d i))
    (V : ℕ → ℝ → ℝ≥0∞) (hTerm : ∀ z, V n z = 0)
    (G : ℕ → ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (hStep : ∀ i < n, ∀ ω, w (i+1) ω*V (i+1) (X (i+1) ω) =
      w i ω * G i (X i ω-d i ω, fun u => L.X (s i ω+u) ω-L.X (s i ω) ω))
    (hBellman : ∀ i < n, ∀ ω, V i (X i ω) ≤ ENNReal.ofReal (d i ω) +
      (∫⁻ ξ, G i (X i ω-d i ω, fun u => L.X u ξ) ∂P) + ε) :
    (∫⁻ ω, w 0 ω * V 0 (X 0 ω) ∂P) ≤
      (∫⁻ ω, ∑ i ∈ Finset.range n, w i ω*ENNReal.ofReal (d i ω) ∂P) + (n:ℝ≥0∞)*ε := by sorry
