-- Prove2me | Theorems.hex_67.hex_a6.Thm_CarbonPricingTraffic_remark_4_1_monotone
-- name    : CarbonPricingTraffic.remark_4_1_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:03:38.405941+00:00
-- url     : https://prove2.me/theorems/67a6cd8b-defa-5961-8806-c0e592103df5
-- title:
--   Remark 4.1 for monotone travel times: weighted scaling of prices
-- statement:
--   Remark 4.1 of the paper, extended from travel times with a convex potential to **monotone** travel times.
--
--   Let $\tau$ be monotone on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad\text{for all }x,y\in F,$$
--   and let the externality functions be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$, with any finite set $J$ of externality classes. Fix a weight vector $w\in\mathbb R^J$ and write
--   $$\tilde G(x)=\sum_{j\in J}w_j\,G_j(x)$$
--   for the weighted total externality. Let $\alpha_1<\alpha_2$, and let $x^1\in\mathrm{WE}(\alpha_1w)$ and $x^2\in\mathrm{WE}(\alpha_2w)$ be Wardrop equilibria for the scaled price vectors. Then:
--
--   1. The weighted externality decreases, quantitatively:
--   $$0\;\le\;\langle\tau(x^2)-\tau(x^1),x^2-x^1\rangle\;\le\;(\alpha_2-\alpha_1)\bigl(\tilde G(x^1)-\tilde G(x^2)\bigr),\qquad\text{so}\qquad \tilde G(x^2)\le\tilde G(x^1).$$
--   2. The travel-time side moves the other way:
--   $$\langle\tau(x^1),x^2-x^1\rangle\;\ge\;\alpha_1\bigl(\tilde G(x^1)-\tilde G(x^2)\bigr),$$
--   and the right-hand side is nonnegative when $\alpha_1\ge0$.
--
--   Remark 4.1 states $\tilde G(x^1)\ge\tilde G(x^2)$ and $\Phi(x^1)\le\Phi(x^2)$ when $\tau$ has a convex potential $\Phi$. Part 1 shows that the externality monotonicity needs only monotone travel times. Part 2 is the analogue of $\Phi(x^1)\le\Phi(x^2)$: by convexity, $\Phi(x^2)-\Phi(x^1)\ge\langle\tau(x^1),x^2-x^1\rangle$. Scaling a fixed price direction $w$ is the search direction used by the binary search that follows the remark.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Remark 4.1, p. 25, extended to monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Remark 4.1 for monotone travel times** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Remark 4.1, p. 25, extended from travel times
with a convex potential to monotone travel times). Let `τ` be monotone on `F`, let the
externalities be constant (`g_{i,p,j} = g0 j (i,p)`), let `w` be a weight vector and let
`G̃(x) = ∑_j w_j G_j(x)`. For prices `α₁ w` and `α₂ w` with `α₁ < α₂` and equilibria
`x₁ ∈ WE(α₁ w)`, `x₂ ∈ WE(α₂ w)`:
(1) `(α₂ − α₁)(G̃(x₁) − G̃(x₂)) ≥ ⟨τ(x₂) − τ(x₁), x₂ − x₁⟩ ≥ 0`, hence `G̃(x₂) ≤ G̃(x₁)`;
(2) `⟨τ(x₁), x₂ − x₁⟩ ≥ α₁ (G̃(x₁) − G̃(x₂))`, which is `≥ 0` when `α₁ ≥ 0`: the travel times
at the lower price do not favour the higher-price equilibrium (the analogue of `Φ(x₁) ≤ Φ(x₂)`). -/
theorem remark_4_1_monotone (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (α₁ α₂ : ℝ) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) (α₁ • w))
    (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) (α₂ • w)) :
    (0 ≤ ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ∧
      ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ≤
        (α₂ - α₁) * (∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁ -
          ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂) ∧
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂ ≤
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁) ∧
    (α₁ * (∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₁ -
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x₂) ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ∧
      (0 ≤ α₁ → 0 ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip))) := by sorry

end CarbonPricingTraffic
