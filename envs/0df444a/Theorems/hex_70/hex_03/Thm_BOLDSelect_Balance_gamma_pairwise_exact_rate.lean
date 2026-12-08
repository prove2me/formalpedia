-- Prove2me | Theorems.hex_70.hex_03.Thm_BOLDSelect_Balance_gamma_pairwise_exact_rate
-- name    : BOLDSelect.Balance.gamma_pairwise_exact_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:45:33.950468+00:00
-- url     : https://prove2.me/theorems/7003c180-4880-518d-802c-23ccefce67d6
-- title:
--   Gamma exact pairwise rate: $-\frac1n\log P(\theta^n_x\le\theta^n_y)\to\sum_i\alpha_ik_i(\frac u{\theta_i}-1-\log\frac u{\theta_i})$
-- statement:
--   **Exact pairwise large-deviations rate for gamma systems (equations (3)–(4) for gamma outputs).**
--
--   Consider the sampling model of the paper with gamma outputs: observations $W_{x,k}$ are mutually independent. $W_{x,k}$ is gamma distributed with shape $k_1>0$ and mean $\theta_1$ (rate $k_1/\theta_1$), and $W_{y,k}$ is gamma distributed with shape $k_2>0$ and mean $\theta_2$, where $0<\theta_2\le\theta_1$. Let $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$ be the sample counts, and let $u>0$ be the weighted harmonic mean
--   $$\frac{\alpha_1k_1+\alpha_2k_2}{u}=\frac{\alpha_1k_1}{\theta_1}+\frac{\alpha_2k_2}{\theta_2}.$$
--   The rate function of a sample mean of gamma$(k,\text{mean }\theta)$ observations is $I(u;\theta)=k\big(\tfrac u\theta-1-\log\tfrac u\theta\big)$. Then for every $\eta>0$, for all sufficiently large $n$,
--   $$e^{-n(\Gamma+\eta)}\le P\big(\theta^n_x\le\theta^n_y\big)\le e^{-n(\Gamma-\eta)},\qquad\Gamma=\alpha_1k_1\Big(\frac u{\theta_1}-1-\log\frac u{\theta_1}\Big)+\alpha_2k_2\Big(\frac u{\theta_2}-1-\log\frac u{\theta_2}\Big).$$
--
--   This is the paper's identity (4) for gamma outputs, including exponential outputs ($k=1$), which are among the distributional examples mentioned on p. 3372. The weighted harmonic mean $u$ solves (9) for gamma rate functions, so $\Gamma$ is the minimum in (4).
--
--   **Formalization Note.** The gamma law with shape $k$ and rate $k/\theta$ is Mathlib's `gammaMeasure k (k / θ)`. The sampling model is `ObsArray P F W`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, eqs. (3)-(4) and (9), instantiated for gamma (including exponential) outputs (p. 3372: examples of other distributional families, Chen and Ryzhov 2019a)

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gamma_pairwise_exact_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (k₁ k₂ θ₁ θ₂ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂) (hθ : θ₂ ≤ θ₁)
    (hFx : F x = gammaMeasure k₁ (k₁ / θ₁)) (hFy : F y = gammaMeasure k₂ (k₂ / θ₂))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (u : ℝ) (hu : 0 < u)
    (hroot : (α₁ * k₁ + α₂ * k₂) / u = α₁ * k₁ / θ₁ + α₂ * k₂ / θ₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (k₁ * (u / θ₁ - 1 - Real.log (u / θ₁))) +
          α₂ * (k₂ * (u / θ₂ - 1 - Real.log (u / θ₂))) + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (k₁ * (u / θ₁ - 1 - Real.log (u / θ₁))) +
          α₂ * (k₂ * (u / θ₂ - 1 - Real.log (u / θ₂))) - η)))) := by sorry

end BOLDSelect.Balance
