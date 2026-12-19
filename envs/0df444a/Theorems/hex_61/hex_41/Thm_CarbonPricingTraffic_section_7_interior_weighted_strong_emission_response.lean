-- Prove2me | Theorems.hex_61.hex_41.Thm_CarbonPricingTraffic_section_7_interior_weighted_strong_emission_response
-- name    : CarbonPricingTraffic.section_7_interior_weighted_strong_emission_response
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:32:59.242745+00:00
-- url     : https://prove2.me/theorems/6141064a-2d93-57e1-b4ee-a97f1faa37ad
-- title:
--   Weighted strong emission response for interior equilibria: κ = μγ²/L_τ²
-- statement:
--   **A sufficient condition for weighted strong emission response: interior equilibria and identifiable emission factors.**
--
--   Consider a traffic network with commodities $i$, path sets $P_i$ and path flows $x\in\mathbb R^{\mathcal P}$. The latency map $\tau$ is, on the feasible flows,
--
--   1. $\mu$-strongly monotone ($\mu>0$): $\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle$;
--   2. $L_\tau$-Lipschitz: $\|\tau(x)-\tau(y)\|\le L_\tau\|x-y\|$.
--
--   There are $J$ externalities with constant factors $g_j$ and totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$. Fix weights $w_j>0$ and write $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$. Assume the emission factors are **$\gamma$-identifiable in the weighted norm** for some $\gamma\ge0$: for every $v\in\mathbb R^J$ and every vector of per-commodity constants $\theta\in\mathbb R^{I}$,
--   $$\gamma\,\|v\|_w\le\Bigl(\sum_{i,p}\Bigl(\sum_jv_jg_{j,(i,p)}-\theta_i\Bigr)^2\Bigr)^{1/2}.$$
--   In words, no nonzero price change can be absorbed by shifting the cost of every path of a commodity by the same amount.
--
--   Let $x$ be a Wardrop equilibrium of the priced game at prices $\lambda$, and $y$ one at prices $\lambda^*$, and suppose both are **interior**: every path carries positive flow. Then
--   $$L_\tau^2\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x)-G_j(y)\bigr)\le-\mu\gamma^2\sum_j\frac{(\lambda_j-\lambda^*_j)^2}{w_j} .$$
--
--   When $L_\tau>0$, this is exactly the weighted $\kappa$-strong emission response assumed in the weighted linear-rate theorems (separate steps $\alpha w_j$), with
--   $$\kappa=\frac{\mu\gamma^2}{L_\tau^2}.$$
--   It thus turns that abstract hypothesis into a checkable condition on the network data, valid whenever the relevant equilibria use every path.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. Norms are Euclidean norms. The identifiability constant is quantified over all $v$ and all per-commodity $\theta$, and the conclusion is stated in a division-free form.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone, L_τ-Lipschitz latency map, weights w_j > 0 and emission factors that are γ-identifiable in the weighted norm (γ‖v‖_w ≤ ‖Σ_j v_j g_j − θ‖ for all v and all per-commodity constants θ): if x, y are interior Wardrop equilibria at prices λ, λ*, then L_τ² Σ_j (λ_j − λ*_j)(G_j(x) − G_j(y)) ≤ −μ γ² Σ_j (λ_j − λ*_j)²/w_j. -/
theorem section_7_interior_weighted_strong_emission_response (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (γ : ℝ) (hγ : 0 ≤ γ)
    (hid : ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2 / w j) ≤ Real.sqrt (∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2))
    (l ls : J → ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) l) (hy : y ∈ N.WE τ (Inst.constExt g0) ls)
    (hxpos : ∀ ip, 0 < x ip) (hypos : ∀ ip, 0 < y ip) :
    Lτ ^ 2 * ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g0) j x -
        Inst.totalExt (Inst.constExt g0) j y) ≤
      -(μ * γ ^ 2 * ∑ j, (l j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
