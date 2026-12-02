-- Prove2me | Theorems.hex_72.hex_97.Thm_DRConvexOpt_Spread_upper_cond_mean
-- name    : DRConvexOpt.Spread.upper_cond_mean
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-10-09T03:39:55.022681+00:00
-- url     : https://prove2.me/theorems/7297144a-9ad2-4ec7-9679-facdf82e8130
-- title:
--   Proof of Proposition 2, p. 40 — for P ∈ 𝒫, E_P[fᵀz̃ | fᵀz̃ ≥ θ] ≤ ρ⁻¹E_P[ũ] + θ
-- statement:
--   Let $f\in\mathbb R^P$, $\theta\in\mathbb R$, $\sigma\ge0$ and $\rho\in(0,1)$, and let $\mathcal P$ be the lifted ambiguity set of Proposition 2: distributions $\mathbb P$ of $(\tilde z,\tilde u,\tilde v,\tilde w)$ on $\mathbb R^P\times\mathbb R^3$ with $\mathbb E_{\mathbb P}[\tilde w]=\sigma$, $\mathbb P[f^\top\tilde z\ge\theta]=\rho$ and, almost surely, $f^\top\tilde z=\theta+\tilde u-\tilde v$, $\tilde w\ge\rho^{-1}\tilde u+(1-\rho)^{-1}\tilde v$, $\tilde u,\tilde v\ge0$. Then every $\mathbb P\in\mathcal P$ satisfies
--
--   $$
--   \mathbb E_{\mathbb P}[f^\top\tilde z\mid f^\top\tilde z\ge\theta]\le\rho^{-1}\,\mathbb E_{\mathbb P}[\tilde u]+\theta .
--   $$
--
--   This is the upper half of the bound on the absolute mean spread of any member of $\mathcal P$.
--
--   **Formalization Note** The conditional means are elementary conditional expectations, $\mathbb E_{\mathbb Q}[f^\top\tilde z\mid A]=\mathbb E_{\mathbb Q}[f^\top\tilde z\,\mathbf 1_A]/\mathbb Q[A]$; both events have probability $\rho$ or $1-\rho$, which are positive because $\rho\in(0,1)$, so no division by zero occurs. An outcome is $\omega=(z,(u,v,w))\in\mathbb R^P\times(\mathbb R\times\mathbb R\times\mathbb R)$, with $\tilde u,\tilde v,\tilde w$ the projections `uOf`, `vOf`, `wOf`; the marginal $\Pi_{\tilde z}\mathbb P$ is the push-forward of $\mathbb P$ under the first projection. Integrability of $\tilde u$, $\tilde v$ and $f^\top\tilde z$ under $\mathbb P$ is not assumed: it follows from $0\le\tilde u\le\rho\tilde w$, $0\le\tilde v\le(1-\rho)\tilde w$ almost surely and the integrability of $\tilde w$. The conditional mean is that of the marginal $\Pi_{\tilde z}\mathbb P$, which is the same number as under $\mathbb P$. The standing hypothesis $\sigma\ge0$ of Proposition 2 is kept.
-- source:
--   Wiesemann, Kuhn & Sim, Distributionally Robust Convex Optimization, Optimization Online preprint 3757 (version of September 22, 2013), p. 40, proof of Proposition 2, first chain display

import Mathlib
import Definitions.hex_28.hex_e5.Def_DRConvexOpt_Spread_Setting

namespace DRConvexOpt.Spread

open MeasureTheory

/-- Proof of Proposition 2, p. 40: for every `P ∈ 𝒫`,
`E_P[fᵀz̃ | fᵀz̃ ≥ θ] ≤ ρ⁻¹ E_P[ũ] + θ`. -/
theorem upper_cond_mean {nP : ℕ} (f : Fin nP → ℝ) (θ σ ρ : ℝ) (hσ : 0 ≤ σ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (μ : Measure ((Fin nP → ℝ) × (ℝ × ℝ × ℝ)))
    (hμ : μ ∈ liftedSpreadSet f θ σ ρ) :
    condMeanGe (μ.map Prod.fst) f θ ≤ ρ⁻¹ * ∫ ω, uOf ω ∂μ + θ := by sorry

end DRConvexOpt.Spread
