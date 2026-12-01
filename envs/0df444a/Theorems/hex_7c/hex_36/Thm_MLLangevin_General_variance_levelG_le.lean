-- Prove2me | Theorems.hex_7c.hex_36.Thm_MLLangevin_General_variance_levelG_le
-- name    : MLLangevin.General.variance_levelG_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:42.17428+00:00
-- url     : https://prove2.me/theorems/7c36a841-005f-56b4-9f3d-2eebd7fc14df
-- title:
--   Variance of one correcting level: $\mathrm{Var}\big(\frac1{T-\tau}\int_\tau^TG^\gamma_sds\big)\le\frac{16e\max(c_2^2,c_2c_4)[f]_1^2}{\alpha(T-\tau)}\gamma^{\mathfrak a}\log\frac1\gamma$
-- statement:
--   Let $W$ be a standard $d$-dimensional Brownian motion, let $b$, $\sigma$ and $f:\mathbb R^d\to\mathbb R$ be Lipschitz, and for a step $\gamma>0$ let
--   $$G^\gamma_s=f\big(\bar X^{\gamma/2,x_0}_{\underline s_\gamma}\big)-f\big(\bar X^{\gamma,x_0}_{\underline s_\gamma}\big),\qquad \underline s_\gamma=\gamma\lfloor s/\gamma\rfloor ,$$
--   where both Euler schemes start at $x_0$ and are driven by $W$. Assume $(\mathbf H_1)$, $(\mathbf H_2)$ and $(\mathbf H_4)$ for $W$ with constants $\alpha>0$, $\mathfrak a\in[1,2]$, $\eta_0$, $c_1(\cdot)$, $c_2$, $c_4$. Let $0\le\tau<T$ and let $\gamma\in(0,\eta_0]$ with $\alpha\gamma\le1$ and $\gamma\le\frac12$. Then
--   $$\operatorname{Var}\Big(\frac1{T-\tau}\int_\tau^T G^\gamma_s\,ds\Big)\le \frac{16\,e\,\alpha^{-1}\max(c_2^2,c_2c_4)\,[f]_1^2}{T-\tau}\;\gamma^{\mathfrak a}\log\Big(\frac1\gamma\Big).$$
--
--   This is Lemma 3.2 of Egéa–Panloup without the standing restriction $\alpha\le1$ (only $\alpha\gamma\le1$ is used). It is the variance estimate of one correcting level of the multilevel occupation measure: the factor $\gamma^{\mathfrak a}$ comes from the $L^2$-confluence $(\mathbf H_2)$ and the decay in $T-\tau$ from the exponential mixing $(\mathbf H_1)$.
--
--   **Formalization Note.** The variance is `evariance`, valued in $[0,\infty]$.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, p. 23, Lemma 3.2 (with c_var = 16eα⁻¹max(c₂², c₂c₄)); here stated without α ≤ 1.

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MLLangevin.General

theorem variance_levelG_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2)
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH2 : H2 P b σ W x₀ η₀ 𝔞 c₂)
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    (τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ < T)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (hαγ : α * γ ≤ 1) (hγ2 : γ ≤ 1 / 2) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Gproc b σ f γ x₀ W s ω) P
      ≤ ENNReal.ofReal (16 * Real.exp 1 * α⁻¹ * max (c₂ ^ 2) (c₂ * c₄) * lipConst f ^ 2
          / (T - τ) * γ ^ 𝔞 * Real.log (1 / γ)) := by sorry

end MLLangevin.General
