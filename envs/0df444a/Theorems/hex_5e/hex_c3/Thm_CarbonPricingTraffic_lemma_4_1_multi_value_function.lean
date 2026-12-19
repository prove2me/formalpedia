-- Prove2me | Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function
-- name    : CarbonPricingTraffic.lemma_4_1_multi_value_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:09:53.412082+00:00
-- url     : https://prove2.me/theorems/5ec3d9c9-eaaf-53f4-9218-d329eeccd472
-- title:
--   Several pollutants: concave value function with equilibrium emissions as supergradients
-- statement:
--   This result extends the potential-based arguments of Lemma 4.1 to several pollutants with separate prices. The minimal value of the priced potential is a concave function of the price vector, the equilibrium emissions form a supergradient of it, and wherever it is differentiable its partial derivatives are exactly the equilibrium emissions.
--
--   Let $F$ be the set of feasible flows and let the travel times $\tau$ have a convex potential $\Phi$ (Definition 4.1). Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(y) = \sum_p g_{j,p}\, y_p$, and for a price vector $\lambda$ let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_j \lambda_j g_{j,p}$. Define the value function
--   $$
--   v(\lambda) = \inf_{y \in F} \Bigl( \Phi(y) + \sum_{j \in J} \lambda_j\, G_j(y) \Bigr), \qquad \lambda \in \mathbb{R}^J .
--   $$
--   Then:
--
--   1. $v$ is concave on $\mathbb{R}^J$.
--   2. For every $\lambda \ge 0$ and every $x \in \mathrm{WE}(\lambda)$, the infimum is attained at $x$:
--   $$
--   v(\lambda) = \Phi(x) + \sum_j \lambda_j G_j(x).
--   $$
--   Moreover, for every $\mu \in \mathbb{R}^J$,
--   $$
--   v(\mu) \le v(\lambda) + \sum_j (\mu_j - \lambda_j)\, G_j(x).
--   $$
--   That is, the emission vector $G(x)$ is a supergradient of $v$ at $\lambda$.
--   3. If $v$ is differentiable at $\lambda \ge 0$, then every $x \in \mathrm{WE}(\lambda)$ satisfies
--   $$
--   G_j(x) = \frac{\partial v}{\partial \lambda_j}(\lambda) \qquad \text{for all } j \in J .
--   $$
--   In particular, all equilibria at such a price emit the same amounts.
--
--   The proof of Lemma 4.1 in the source compares the optimal values of $\Phi_{\lambda_1}$ and $\Phi_{\lambda_2}$ for a single pollutant, and Remark 4.1 treats one weighted combination of the pollutants. The value function packages this comparison for the full price vector. Item 2 says that emissions are the "marginal value" of a price increase, an envelope identity. The vector monotonicity $\sum_j (\lambda'_j - \lambda_j)(G_j(x') - G_j(x)) \le 0$ of [lemma_4_1_multi](p2m:theorem/def57852-d16c-580f-837f-7643319df7a2) is the monotonicity of this supergradient.
--
--   **Formalization Note.** The infimum is a real `sInf` of the image of $F$. It is attained because $F$ is compact and nonempty and $\Phi$ is continuous on $F$. Differentiability in item 3 is a Fréchet derivative `D` on $\mathbb{R}^J$, and $\partial v/\partial\lambda_j = D(e_j)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Proposition 4.1 (p. 18); proof of Lemma 4.1 and Remark 4.1 (p. 25). Value-function form for a full price vector of several pollutants.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Several pollutants: the potential value function is concave, and its supergradients and
partial derivatives are the equilibrium emissions** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: Proposition 4.1, p. 18; the proof of
Lemma 4.1 and Remark 4.1, p. 25, which compare the minimal values of `Φ_λ = Φ + λ G` for one
externality class or one weighted class). Let `τ` have a convex potential `Φ` on `F`, let the
externalities be constant, `g_{j,p}`, and let
`v(λ) = inf_{y ∈ F} (Φ(y) + ∑_j λ_j G_j(y))` for `λ ∈ ℝ^J`.
1. `v` is concave on `ℝ^J`.
2. For `λ ≥ 0` and every `x ∈ WE(λ)`: `v(λ) = Φ(x) + ∑_j λ_j G_j(x)`, and
   `v(μ) ≤ v(λ) + ∑_j (μ_j − λ_j) G_j(x)` for all `μ ∈ ℝ^J`, so `G(x)` is a supergradient of `v` at `λ`.
3. If `v` is differentiable at `λ ≥ 0` with derivative `D`, then every `x ∈ WE(λ)` has
   `G_j(x) = ∂v/∂λ_j (λ) = D(e_j)` for all `j`. -/
theorem lemma_4_1_multi_value_function (N : Inst) {J : Type} [Fintype J] [DecidableEq J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) :
    let v : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g0) j y) '' N.feasible)
    ConcaveOn ℝ Set.univ v ∧
    (∀ l : J → ℝ, (∀ j, 0 ≤ l j) → ∀ x ∈ N.WE τ (Inst.constExt g0) l,
      v l = Φ x + ∑ j, l j * Inst.totalExt (Inst.constExt g0) j x ∧
      ∀ μ : J → ℝ, v μ ≤ v l + ∑ j, (μ j - l j) * Inst.totalExt (Inst.constExt g0) j x) ∧
    (∀ l : J → ℝ, (∀ j, 0 ≤ l j) → ∀ D : (J → ℝ) →L[ℝ] ℝ, HasFDerivAt v D l →
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, ∀ j,
        Inst.totalExt (Inst.constExt g0) j x = D (Pi.single j 1)) := by sorry

end CarbonPricingTraffic
