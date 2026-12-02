-- Prove2me | Theorems.hex_5a.hex_21.Thm_MLLangevin_General_bias_estimator_le
-- name    : MLLangevin.General.bias_estimator_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:41:54.938069+00:00
-- url     : https://prove2.me/theorems/5a213502-3f36-5f65-9950-2485eeb0a4b0
-- title:
--   Bias of the multilevel occupation estimator, warm start $\tau\ge0$ (Proposition 3.2, sharpened)
-- statement:
--   Let $(B^{(r)})_{r\ge0}$ be standard $d$-dimensional Brownian motions on a probability space $(\Omega,\mathcal F,\mathbb P)$, let $b:\mathbb R^d\to\mathbb R^d$, $\sigma:\mathbb R^d\to\mathcal L(\mathbb R^d)$ and $f:\mathbb R^d\to\mathbb R$ be Lipschitz, and let $\bar X^{\gamma,x_0}$ denote the Euler scheme with step $\gamma$ started at $x_0$. Assume $(\mathbf H_1)$ and $(\mathbf H_4)$ for every driving motion $B^{(r)}$ and $(\mathbf H_3)$, with constants $\alpha>0$, $\eta_0$, $c_1(\cdot)$, $c_3$, $c_4$, $\delta$, and with $\mathfrak a\ge1$. Let $\gamma_0\in(0,\eta_0]$, $\gamma_r=\gamma_0 2^{-r}$, $R\in\mathbb N$, $T_0>0$, $T_r=T_0\,2^{-\frac{1+\mathfrak a}2 r}$ and $\tau\ge0$ with $2\tau\le T_R$. Then the multilevel estimator $\mathcal Y=\mathcal Y(R,(\gamma_r)_r,\tau,(T_r)_r,x_0,f)$ of (7) is integrable and
--
--   $$\big|\mathbb E[\mathcal Y]-\pi(f)\big|\le c_3[f]_1\gamma_R^{\delta}+\frac{8e^{\alpha\gamma_0}c_1(x_0)[f]_1}{\alpha T_0}\,e^{-\alpha\tau}\,2^{\frac{1+\mathfrak a}{2}R}.$$
--
--   This is the bias estimate (30) of Proposition 3.2 of Egéa–Panloup, in the slightly sharper form produced by its proof: the warm start may be $\tau=0$, $R=0$ is allowed, and the constant $e^{2\alpha\gamma_0}$ is improved to $e^{\alpha\gamma_0}$. It is the bias half of the mean-squared error bound of Proposition 3.1.
--
--   **Formalization Note.** $[f]_1$ is `lipConst f`, $\gamma_r$ is `levelStep γ₀ r`, and $T_r$ is `geomHorizon T₀ 𝔞 r`. Independence of the driving motions is not needed for the bias.
-- source:
--   Egéa–Panloup, Multilevel-Multistep Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, p. 22–23, Proposition 3.2, inequalities (30)–(31) and their proof.

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MLLangevin.General

theorem bias_estimator_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f)
    (π : Measure (Rd d)) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 δ η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₃ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH3 : H3 f π πγ η₀ 𝔞 δ c₃)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (R : ℕ) (τ T₀ : ℝ) (hτ : 0 ≤ τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    Integrable (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P ∧
      |∫ ω, estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f ω ∂P - ∫ y, f y ∂π|
        ≤ c₃ * lipConst f * levelStep γ₀ R ^ δ
          + 8 * Real.exp (α * γ₀) * c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
            * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) := by sorry

end MLLangevin.General
