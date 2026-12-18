-- Prove2me | Theorems.hex_87.hex_67.Thm_SFTvsICL_proposition_g_1
-- name    : SFTvsICL.proposition_g_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:42.129854+00:00
-- url     : https://prove2.me/theorems/87671059-8bad-58d8-9bd4-7ae9124b2c6c
-- title:
--   Proposition G.1 — mean-squared error of an affine estimator with a random reference mean
-- statement:
--   Let $\theta^*\sim N(0,\Sigma^*)$, and let $m$ be a random vector with mean $\mu_m$ and covariance $\Sigma_m$. Let $X\in\mathbb R^{n\times d}$ be fixed and $Y=X\theta^*+\varepsilon$ with $\varepsilon\sim N(0,\sigma^2I_n)$, where $\varepsilon,\theta^*,m$ are independent. For a fixed $K\in\mathbb R^{d\times n}$, the affine estimator $\hat\theta=m+K(Y-Xm)$ satisfies
--   $$\mathbb E\|\hat\theta-\theta^*\|^2=\mathrm{tr}\big((I-KX)(\Sigma^*+\Sigma_m+\mu_m\mu_m^\top)(I-KX)^\top\big)+\sigma^2\mathrm{tr}(K^\top K).$$
--
--   Differences from the source:
--   - encoding: m a random vector with expectation μ_m and covariance Σ_m → m square integrable (MemLp m 2) with ∫m_i = μ_m,i and ∫(m_i − μ_m,i)(m_j − μ_m,j) = Σ_m,ij; reason: a covariance exists only for square-integrable vectors
--   - encoding: ε, θ* and m independent → (θ*, m) independent of ε, and θ* independent of m; reason: equivalent to mutual independence of the three
--   - encoding: E‖θ̂ − θ*‖² → lower Lebesgue integral of ‖θ̂ − θ*‖² in ℝ≥0∞, equal to ENNReal.ofReal of the right-hand side; reason: the integrand is nonnegative; no junk value
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.1, p. 69

import Mathlib
import Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat

namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Proposition G.1** (arXiv:2607.14371v1, p. 69). Let `θ* ~ N(0, Σ*)`, let `m` be a random vector
with mean `μ_m` and covariance `Σ_m` (square integrable), `X ∈ ℝ^{n×d}` fixed, `Y = Xθ* + ε` with
`ε ~ N(0, σ²I_n)`, and `ε, θ*, m` independent. For a fixed `K ∈ ℝ^{d×n}`, the affine estimator
`θ̂ = m + K(Y − Xm)` has
`E‖θ̂ − θ*‖² = tr((I − KX)(Σ* + Σ_m + μ_mμ_mᵀ)(I − KX)ᵀ) + σ² tr(KᵀK)`. -/
theorem proposition_g_1 {d n : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (K : Matrix (Fin d) (Fin n) ℝ)
    (Sstar Sm : Matrix (Fin d) (Fin d) ℝ) (μm : Fin d → ℝ) (sig : ℝ) (hS : Sstar.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θs m : Ω → Vec d) (ε : Ω → Vec n) (hθ : HasLaw θs (multivariateGaussian 0 Sstar) P)
    (hε : HasLaw ε (multivariateGaussian 0 (sig ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hm : MemLp m 2 P) (hmean : ∀ i, ∫ ω, m ω i ∂P = μm i)
    (hcov : ∀ i j, ∫ ω, (m ω i - μm i) * (m ω j - μm j) ∂P = Sm i j)
    (hind : IndepFun (fun ω => (θs ω, m ω)) ε P) (hind' : IndepFun θs m P) :
    ∫⁻ ω, ENNReal.ofReal (∑ j, ((m ω).ofLp + K *ᵥ (X *ᵥ (θs ω).ofLp + (ε ω).ofLp -
        X *ᵥ (m ω).ofLp) - (θs ω).ofLp) j ^ 2) ∂P =
      ENNReal.ofReal (trace ((1 - K * X) * (Sstar + Sm + vecMulVec μm μm) * (1 - K * X)ᵀ) +
        sig ^ 2 * trace (Kᵀ * K)) := by sorry

end SFTvsICL
