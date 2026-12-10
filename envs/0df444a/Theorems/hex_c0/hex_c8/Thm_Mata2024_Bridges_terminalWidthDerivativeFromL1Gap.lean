-- Prove2me | Theorems.hex_c0.hex_c8.Thm_Mata2024_Bridges_terminalWidthDerivativeFromL1Gap
-- name    : Mata2024.Bridges.terminalWidthDerivativeFromL1Gap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:43:07.455973+00:00
-- url     : https://prove2.me/theorems/c0c8e7a7-c620-5b66-8ebc-524d5405a097
-- title:
--   terminalWidthDerivativeFromL1Gap
-- statement:
--   Lipschitz comparison and dominated convergence turn an L¹ reserve-gap limit into the payoff derivative.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.terminalWidthDerivativeFromL1Gap {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : ℝ→ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ x ≥ 0, ∀ y ≥ 0, |w x-w y| ≤ C*|x-y|)
    (B : A→ℝ) (hmB : Measurable B) (hB : ∀ a,0 ≤ B a)
    (s : ℝ→ℝ) (hs : ∀ x ≥ 0, Tendsto (fun ε : ℝ => (w (x+ε)-w x)/ε) (𝓝[>] 0) (𝓝 (s x)))
    (m : A→ℝ) (hm : Measurable m) (hM : ∀ a,m a=0 ∨ m a=1)
    (d : ℝ→A→ℝ) (hmd : ∀ ε > 0,Measurable (d ε))
    (hD : ∀ ε > 0,∀ᵐ a ∂μ,d ε a ∈ Icc (0:ℝ) 1)
    (hL1 : Tendsto (fun ε : ℝ => ∫ a,|d ε a-m a| ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ a,(w (B a+ε*d ε a)-w (B a))/ε ∂μ) (𝓝[>] 0)
      (𝓝 (∫ a,m a*s (B a) ∂μ)) := by sorry
