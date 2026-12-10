-- Prove2me | Theorems.hex_ce.hex_63.Thm_Mata2024_Bridges_terminalWidthProductDerivative
-- name    : Mata2024.Bridges.terminalWidthProductDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:48:17.407971+00:00
-- url     : https://prove2.me/theorems/ce63884b-843c-51ef-8072-bc75ff329798
-- title:
--   terminalWidthProductDerivative
-- statement:
--   Recover the original discounted occupation derivative from the exponential-product difference quotient.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.terminalWidthProductDerivative {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : ℝ→ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ x ≥ 0, ∀ y ≥ 0, |w x-w y| ≤ C*|x-y|)
    (s : ℝ→ℝ) (hs : ∀ x ≥ 0, Tendsto (fun ε : ℝ => (w (x+ε)-w x)/ε) (𝓝[>]0) (𝓝 (s x)))
    (B : ℝ→A→ℝ) (b : ℝ) (hmB : ∀ u,Measurable (B u)) (hB : ∀ u a,0≤B u a)
    (m : A→ℝ) (hm : Measurable m) (hM : ∀ a,m a=0 ∨ m a=1)
    (hD : ∀ ε > 0,∀ᵐ a ∂μ,(B (b+ε) a-B b a)/ε ∈ Icc (0:ℝ) 1)
    (hL1 : Tendsto (fun ε : ℝ => ∫ a, |(B (b+ε) a-B b a)/ε-m a| ∂μ) (𝓝[>]0) (𝓝 0))
    (O : ℝ→ℝ) (α z : ℝ) (hα : 0<α)
    (hi : ∀ u ≥ b, Integrable (fun a => w (B u a)) μ)
    (hEq : ∀ u ≥ b, (∫ a,w (B u a) ∂μ)=α*O u)
    (hR : (∫ a,m a*s (B b a) ∂μ)=α*z) :
    Tendsto (fun ε : ℝ => (O (b+ε)-O b)/ε) (𝓝[>]0) (𝓝 z) := by sorry
