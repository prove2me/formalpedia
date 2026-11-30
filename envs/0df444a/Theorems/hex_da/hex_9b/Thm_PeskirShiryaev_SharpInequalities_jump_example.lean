-- Prove2me | Theorems.hex_da.hex_9b.Thm_PeskirShiryaev_SharpInequalities_jump_example
-- name    : PeskirShiryaev.SharpInequalities.jump_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:21.581987+00:00
-- url     : https://prove2.me/theorems/da9b16cc-6bd3-4697-bf7c-dbfb1439a141
-- title:
--   A one-jump martingale on the canonical path space
-- statement:
--   Let $T$ be a random variable with law $\nu$ on $(0,\infty)$, let $\varphi$ be a continuous nondecreasing function with $\varphi(0)\ge x\ge0$, and let $\psi$ be measurable with $0\le\psi(r)\le\varphi(r)$ for $r>0$. Assume $\varphi(T)$ is integrable and the martingale condition
--
--   $$\mathbb E[\psi(T);\,T>u]=\varphi(u)\,\mathbb P(T>u)\qquad(u\ge0)$$
--
--   holds. Consider the process $Z_t=x$ for $t<1$ and, for $t\ge1$, $Z_t=\varphi(t-1)$ if $t-1<T$ and $Z_t=\psi(T)$ otherwise: it rises along $\varphi$ and jumps once, at time $1+T$, down to $\psi(T)$.
--
--   Then there is a realization on the canonical path space $\mathbb R^{[0,\infty)}$ (product $\sigma$-algebra) with a probability measure, a filtration, a process and a terminal variable $L$ such that the process is a nonnegative càdlàg uniformly integrable submartingale started at $x$, converges almost surely to $L$, $L$ has the law of $\psi(T)$ (so every logarithmic cost expectation of $L$ equals that of $\psi$ under $\nu$), and
--
--   $$\mathbb E\sup_{t>0}Z_t=\int\varphi\,d\nu .$$
--
--   Such processes realize the equality cases of Corollary 19.6: the running maximum increases continuously and the process ends on the optimal boundary $\psi=g_*(\varphi)$.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, Corollary 19.6 (sharpness), equality rules (19.2.2) and (19.2.30)

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem jump_example (x : ℝ) (hx : 0 ≤ x) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Iic 0) = 0) (φ ψ : ℝ → ℝ) (hφc : Continuous φ) (hφm : Monotone φ)
    (hφ0 : x ≤ φ 0) (hψm : Measurable ψ) (hψ0 : ∀ r, 0 ≤ ψ r)
    (hψφ : ∀ r, 0 < r → ψ r ≤ φ r) (hφi : Integrable φ ν)
    (hmart : ∀ u, 0 ≤ u → ∫ r in Set.Ioi u, ψ r ∂ν = φ u * ν.real (Set.Ioi u)) :
    ∃ (Q : Measure (ℝ≥0 → ℝ))
      (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (L : (ℝ≥0 → ℝ) → ℝ),
      IsProbabilityMeasure Q ∧ IsUICadlagSubmartingale Q 𝒢 Z x ∧
      AEMeasurable L Q ∧ (∀ᵐ ω ∂Q, Tendsto (fun t => Z t ω) atTop (𝓝 (L ω))) ∧
      (∀ k, costExpectation Q k L = costExpectation ν k ψ) ∧
      fullMaximumExpectation Q Z = ((∫ r, φ r ∂ν : ℝ) : EReal) := by sorry

end PeskirShiryaev.SharpInequalities
