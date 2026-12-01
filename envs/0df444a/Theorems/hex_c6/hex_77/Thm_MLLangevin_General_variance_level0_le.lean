-- Prove2me | Theorems.hex_c6.hex_77.Thm_MLLangevin_General_variance_level0_le
-- name    : MLLangevin.General.variance_level0_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:42.363155+00:00
-- url     : https://prove2.me/theorems/c67722aa-db0a-516c-a039-3f018a0f81bc
-- title:
--   Variance of the coarse occupation average: $\mathrm{Var}\big(\frac1{T-\tau}\int_\tau^Tf(\bar X^{\gamma,x_0}_{\underline s_\gamma})ds\big)\le\frac{4[f]_1^2c_4^2}{\alpha(T-\tau)}$
-- statement:
--   Let $W$ be a standard $d$-dimensional Brownian motion, let $b$, $\sigma$ and $f:\mathbb R^d\to\mathbb R$ be Lipschitz and let $\bar X^{\gamma,x_0}$ be the Euler scheme with step $\gamma$ started at $x_0$ and driven by $W$. Assume $(\mathbf H_1)$ and $(\mathbf H_4)$ for $W$ with constants $\alpha>0$, $\eta_0$, $c_1(\cdot)$, $c_4$. Let $0\le\tau<T$ and $\gamma\in(0,\eta_0]$ with $\alpha\gamma\le1$. Then
--   $$\operatorname{Var}\Big(\frac1{T-\tau}\int_\tau^T f\big(\bar X^{\gamma,x_0}_{\underline s_\gamma}\big)\,ds\Big)\le\frac{4\,[f]_1^2\,c_4^2}{\alpha\,(T-\tau)},\qquad \underline s_\gamma=\gamma\lfloor s/\gamma\rfloor .$$
--
--   This is the bound on the first (coarse) term of the variance decomposition (38) in the proof of Proposition 3.3 of Egéa–Panloup: the covariances of $f(\bar X_{k\gamma})$ and $f(\bar X_{j\gamma})$ decay like $[f]_1^2c_4^2e^{-\alpha\gamma|j-k|}$ by the Markov property and $(\mathbf H_1)$, which makes the variance of the occupation average decrease like $1/(T-\tau)$.
--
--   **Formalization Note.** The variance is `evariance`, valued in $[0,\infty]$.
-- source:
--   Egéa–Panloup, arXiv:2109.07753v2, pp. 25–26, proof of Proposition 3.3, bound on the first term of (38) (Var((T₀−τ)⁻¹∫_τ^{T₀} f(X̄^{γ₀,x₀}_{s̲γ₀})ds) ≲ [f]₁²c₄²/(α T₀)).

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MLLangevin.General

theorem variance_level0_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₄ : ℝ) (hα : 0 < α)
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    (τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ < T)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (hαγ : α * γ ≤ 1) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, f (eulerChain b σ γ x₀ W ⌊s / γ⌋₊ ω)) P
      ≤ ENNReal.ofReal (4 * lipConst f ^ 2 * c₄ ^ 2 / (α * (T - τ))) := by sorry

end MLLangevin.General
