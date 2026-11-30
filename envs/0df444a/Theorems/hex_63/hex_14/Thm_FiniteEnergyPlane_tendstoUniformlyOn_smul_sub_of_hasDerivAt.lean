-- Prove2me | Theorems.hex_63.hex_14.Thm_FiniteEnergyPlane_tendstoUniformlyOn_smul_sub_of_hasDerivAt
-- name    : FiniteEnergyPlane.tendstoUniformlyOn_smul_sub_of_hasDerivAt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T23:20:20.399628+00:00
-- url     : https://prove2.me/theorems/63141114-7ab1-5545-88d8-272fc3cdfae3
-- title:
--   Difference quotients of a one-parameter family converge uniformly on a compact set
-- statement:
--   Let $X$ be a pseudometric space, $K\subseteq X$ compact, $E$ a real normed space, $\delta>0$, and $\Phi,\Phi':\mathbb{R}\times X\to E$. Suppose that for every $z\in K$ the curve $\beta\mapsto\Phi(\beta,z)$ is differentiable at every $\beta\in(-\delta,\delta)$ with derivative $\Phi'(\beta,z)$, and that $(\beta,z)\mapsto\Phi'(\beta,z)$ is continuous on $[-\delta,\delta]\times K$. Then
--   $$\frac{\Phi(\alpha,z)-\Phi(0,z)}{\alpha}\longrightarrow\Phi'(0,z)\qquad(\alpha\to0,\ \alpha\neq0)$$
--   uniformly in $z\in K$.
--
--   Role: a general statement on difference quotients of a one-parameter family, uniform over a compact parameter set; it applies to families such as $\alpha\mapsto f(e^{i\alpha}z)$ on a closed disk, with values in any normed space (e.g. operator-valued coefficients).
--
--   **Formalization Note** The difference quotient is `α⁻¹ • (Φ α z - Φ 0 z)`, the limit is `Φ' 0`, the filter is `𝓝[≠] 0` and uniform convergence on `K` is `TendstoUniformlyOn`. Continuity of $\Phi'$ is `ContinuousOn` of the uncurried map on `Set.Icc (-δ) δ ×ˢ K`.
-- source:
--   Elementary real analysis

import Mathlib

namespace FiniteEnergyPlane

open Filter Topology Metric

/-- Let `K` be a compact subset of a pseudometric space, `δ > 0`, and `Φ : ℝ → X → E` such that for every
`z ∈ K` the curve `β ↦ Φ β z` has derivative `Φ' β z` at every `β ∈ (-δ, δ)`, with `(β, z) ↦ Φ' β z`
continuous on `[-δ, δ] × K`. Then the difference quotients `α⁻¹ (Φ α z - Φ 0 z)` converge to `Φ' 0 z`
uniformly for `z ∈ K` as `α → 0`, `α ≠ 0`. -/
theorem tendstoUniformlyOn_smul_sub_of_hasDerivAt {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set X) (hK : IsCompact K) (Φ Φ' : ℝ → X → E)
    (δ : ℝ) (hδ : 0 < δ)
    (hΦ : ∀ z ∈ K, ∀ β ∈ Set.Ioo (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' β z) β)
    (hΦ' : ContinuousOn (fun q : ℝ × X => Φ' q.1 q.2) (Set.Icc (-δ) δ ×ˢ K)) :
    TendstoUniformlyOn (fun α z => α⁻¹ • (Φ α z - Φ 0 z)) (Φ' 0) (𝓝[≠] 0) K := by
  sorry

end FiniteEnergyPlane
