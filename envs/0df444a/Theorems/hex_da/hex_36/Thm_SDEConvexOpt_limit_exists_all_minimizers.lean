-- Prove2me | Theorems.hex_da.hex_36.Thm_SDEConvexOpt_limit_exists_all_minimizers
-- name    : SDEConvexOpt.limit_exists_all_minimizers
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-31T04:27:39.178566+00:00
-- url     : https://prove2.me/theorems/da36fe17-7cfa-49a4-8557-b5903c6e6fe0
-- title:
--   Separability step, p.10 — a.s., $\lim_t\|X(t)-x^\star\|$ exists simultaneously for every $x^\star\in\mathcal S$
-- statement:
--   Let $f:\mathbb R^d\to\mathbb R$ satisfy (H0) (convex, $C^1$, with $L$-Lipschitz gradient, and $\mathcal S=\operatorname{argmin} f\neq\emptyset$) and let $\sigma:\mathbb R_+\times\mathbb R^d\to\mathbb R^{d\times m}$ satisfy (H) (measurable, with bounded entries that are $l_0$-Lipschitz in $x$ uniformly in $t$). Let $W$ be an $m$-dimensional Brownian motion with respect to a filtration $(\mathcal F_t)_{t\ge0}$ on a probability space $(\Omega,\mathcal F,\mathbb P)$, let $X_0\in\mathbb R^d$, and let $X$ be a solution of
--   $$
--   dX(t)=-\nabla f(X(t))\,dt+\sigma(t,X(t))\,dW(t),\qquad X(0)=X_0, \tag{SDE}
--   $$
--   lying in $S^2_d$, i.e. $\mathbb E\big(\sup_{t\in[0,T]}\|X(t)\|^2\big)<\infty$ for every $T\ge0$. Assume moreover that the noise is square integrable in time: with $\sigma_\infty(t)=\sup_{x\in\mathbb R^d}\|\sigma(t,x)\|_F$, $\int_0^\infty\sigma_\infty(t)^2\,dt<\infty$.
--
--   Then there is one event of probability one on which, for **every** $x^\star\in\mathcal S$, the limit
--   $$
--   \lim_{t\to\infty}\|X(\omega,t)-x^\star\|
--   $$
--   exists and is finite.
--
--   The quantifier order (one event for all $x^\star$) is stronger than (3.3) and is what Opial's lemma needs for part (iv) of Theorem 3.1.
--
--   Differences from the source:
--   - reading: W is "the m-dimensional Brownian motion" on $(\Omega,\mathcal F,\{\mathcal F_t\},\mathbb P)$ (p.2); "a $\mathcal F_t$-adapted m-dimensional Brownian Motion" (A.1), p.34 → `IsFBrownian`: a standard m-dimensional Brownian motion, adapted to $\mathcal F$, with $W(t)-W(s)$ independent of $\mathcal F_s$ for $s\le t$; reason: the standard meaning of a Brownian motion with respect to a filtration; with adaptedness alone the stochastic integrals of p.10 need not be martingales and the cited existence theorems do not apply
--   - reading: initial condition $X_0$ → a deterministic $X_0\in\mathbb R^d$; reason: p.2 gives (GF) the initial condition $X_0\in\mathbb R^d$, and the proof of (i), p.10, uses $\|X_0-x^\star\|^2/2$ outside every expectation
--   - encoding: solutions are progressively measurable processes with almost surely continuous paths, taken modulo indistinguishability (the relation $\mathcal R$ and $S^0_d$, p.7) → `SolvesSDE`: adapted processes with every path continuous, the integral equation outside one null set; reason: adapted plus continuous gives progressive measurability; when $\mathcal F_0$ contains the null sets every class of $S^0_d$ has such a representative, and every conclusion is invariant under indistinguishability
--   - encoding: "the" solution of (SDE) → every solution of (SDE) in $S^2_d$; reason: Theorem 3.1 makes the solution unique in $S^2_d$ up to indistinguishability, and the conclusion is invariant under indistinguishability
--   - encoding: $\mathbb R^d$, $\mathbb R^{d\times m}$ with $\|\cdot\|_F$, $t\ge0$, expectations, $\sigma_\infty\in L^2(\mathbb R_+)$, $\min f$ → `SDEState d`, `Diffusion d m` (Euclidean norm on $d\times m$ entries = Frobenius), `ℝ≥0`, lower Lebesgue integrals in `ℝ≥0∞`, `SigmaInfL2`, `⨅ x, f x`; reason: Lean conventions; the same instances (all integrands are nonnegative, and $\min f=\inf f$ since $\mathcal S\neq\emptyset$)
-- source:
--   Maulen S., Fadili, Attouch, An SDE perspective on stochastic convex optimization, arXiv:2207.02750v1, §3.1, proof of Theorem 3.1(ii), separability argument, p.10

import Definitions.hex_be.hex_cc.Def_SDEConvexOpt_H0
import Definitions.hex_1e.hex_54.Def_SDEConvexOpt_HypH
import Definitions.hex_87.hex_3d.Def_SDEConvexOpt_IsFBrownian
import Definitions.hex_2f.hex_9d.Def_SDEConvexOpt_SolvesSDE
import Definitions.hex_6d.hex_46.Def_SDEConvexOpt_InS
import Definitions.hex_73.hex_12.Def_SDEConvexOpt_SigmaInfL2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace

namespace SDEConvexOpt

open EthierKurtz

/-- The separability step of Maulen S., Fadili, Attouch, arXiv:2207.02750v1, §3.1, proof of
Theorem 3.1(ii), p.10: under (H0), (H) and `σ∞ ∈ L²(ℝ₊)`, there is one event of probability one on
which `lim_{t→∞} ‖X(ω, t) − x⋆‖` exists for every `x⋆ ∈ S` simultaneously ("the previous limit
exists on a set of probability 1 independently of x⋆").

**Formalization Note** `ℝ^d` is `SDEState d`, matrices are `Diffusion d m` (Frobenius norm), time is `ℝ≥0`, `W` is an
`𝓕`-Brownian motion (`IsFBrownian`), `X₀ ∈ ℝ^d` is deterministic, and `X` is any solution of (SDE)
(`SolvesSDE` with drift `−∇f`) in `S²_d`; by Theorem 3.1 that is the unique solution. The quantifier order is `∀ᵐ ω, ∀ x⋆ ∈ S`, stronger than (3.3)
(`∀ x⋆ ∈ S, ∀ᵐ ω`). "The limit exists" means a finite real limit. -/
theorem limit_exists_all_minimizers {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : ℝ≥0 → Ω → SDEState m) (hW : IsFBrownian P ℱ W) (X₀ : SDEState d)
    (f : SDEState d → ℝ) (L : ℝ≥0) (hf : H0 f L)
    (σ : ℝ≥0 × SDEState d → Diffusion d m) (hσ : HypH σ)
    (hL2 : SigmaInfL2 σ)
    (X : ℝ≥0 → Ω → SDEState d)
    (hX : SolvesSDE P ℱ (fun p => -gradient f p.2) σ W X₀ X) (hX2 : InS 2 P X) :
    ∀ᵐ ω ∂P, ∀ xs ∈ argminSet f, ∃ ℓ : ℝ, Tendsto (fun t => ‖X t ω - xs‖) atTop (𝓝 ℓ) := by sorry

end SDEConvexOpt
