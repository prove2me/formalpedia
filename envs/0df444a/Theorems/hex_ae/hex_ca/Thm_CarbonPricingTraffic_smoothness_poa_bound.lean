-- Prove2me | Theorems.hex_ae.hex_ca.Thm_CarbonPricingTraffic_smoothness_poa_bound
-- name    : CarbonPricingTraffic.smoothness_poa_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:14.793982+00:00
-- url     : https://prove2.me/theorems/aecac3ed-80ce-5a10-b0d6-3a10caabf522
-- title:
--   Smoothness bounds the price of anarchy by $\alpha/(1-\beta)$
-- statement:
--   Let $P$ be a finite set of paths, $F\subseteq\mathbb R^P$ a set of feasible path flows, and $\tau:\mathbb R^P\to\mathbb R^P$ a travel time function. Write $\langle u,v\rangle=\sum_{p\in P}u_pv_p$. Let $\alpha>0$ and $\beta<1$.
--
--   1. Suppose $\tau$ is $(\alpha,\beta)$-smooth on $F$ (inequality (3)):
--   $$
--   \langle\tau(x),y\rangle\le\alpha\langle\tau(y),y\rangle+\beta\langle\tau(x),x\rangle\qquad(x,y\in F).
--   $$
--   Let $x\in F$ be a Wardrop equilibrium in variational-inequality form, $\langle\tau(x),z-x\rangle\ge0$ for all $z\in F$. Then for every $y\in F$
--   $$
--   \alpha\langle\tau(y),y\rangle\ \ge\ \langle\tau(x),y-\beta x\rangle\ =\ \langle\tau(x),y-x\rangle+(1-\beta)\langle\tau(x),x\rangle\ \ge\ (1-\beta)\langle\tau(x),x\rangle,
--   $$
--   and consequently
--   $$
--   \langle\tau(x),x\rangle\le\frac{\alpha}{1-\beta}\,\langle\tau(y),y\rangle .
--   $$
--   2. If $\langle\tau(x)-\tau(y),y\rangle\le\beta\langle\tau(x),x\rangle$ for all $x,y\in F$, then $\tau$ is $(1,\beta)$-smooth on $F$.
--
--   Taking $y$ to be a system optimum, the first part says that the total travel time of a Wardrop equilibrium is at most $\alpha/(1-\beta)$ times the optimum. So the smoothness ratio $R(\mathcal C)$ bounds the price of anarchy. The second part gives $R(\mathcal C)\le 1/(1-\beta(\mathcal C))$ in terms of the Correa–Schulz–Stier-Moses parameter $\beta(\mathcal C)$. Theorem 3.4 transfers the same argument from travel times to externalities.
--
--   **Formalization Note** The parameter $\beta$ is only required to satisfy $\beta<1$; the source's restriction $\beta\ge0$ is not needed for these implications.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14, Definition 3.1, inequality (3) and the subsequent display; final sentence of that paragraph (all c in C are (1, β(C))-smooth)

import Mathlib

namespace CarbonPricingTraffic

/-- **Smoothness bound on the price of anarchy** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14, the display after Definition 3.1).
Let `τ` be `(α, β)`-smooth on a feasible set `F` of path flows (inequality (3)), and let `x ∈ F`
solve the variational inequality `⟨τ(x), z - x⟩ ≥ 0` for all `z ∈ F` (a Wardrop equilibrium).
Then for every `y ∈ F`,
`α ⟨τ(y), y⟩ ≥ ⟨τ(x), y - β x⟩ = ⟨τ(x), y - x⟩ + (1 - β) ⟨τ(x), x⟩ ≥ (1 - β) ⟨τ(x), x⟩`,
so `⟨τ(x), x⟩ ≤ α / (1 - β) · ⟨τ(y), y⟩`. Moreover, if
`⟨τ(x) - τ(y), y⟩ ≤ β ⟨τ(x), x⟩` for all `x, y ∈ F` (the parameter `β(C)` of Correa et al.),
then `τ` is `(1, β)`-smooth. -/
theorem smoothness_poa_bound {P : Type} [Fintype P] (F : Set (P → ℝ))
    (τ : (P → ℝ) → P → ℝ) (α β : ℝ) (hα : 0 < α) (hβ : β < 1) :
    ((∀ x ∈ F, ∀ y ∈ F, ∑ p, τ x p * y p ≤ α * ∑ p, τ y p * y p + β * ∑ p, τ x p * x p) →
      ∀ x ∈ F, (∀ z ∈ F, 0 ≤ ∑ p, τ x p * (z p - x p)) → ∀ y ∈ F,
        α * ∑ p, τ y p * y p ≥ ∑ p, τ x p * (y p - β * x p) ∧
        ∑ p, τ x p * (y p - β * x p) =
          ∑ p, τ x p * (y p - x p) + (1 - β) * ∑ p, τ x p * x p ∧
        (1 - β) * ∑ p, τ x p * x p ≤ α * ∑ p, τ y p * y p ∧
        ∑ p, τ x p * x p ≤ α / (1 - β) * ∑ p, τ y p * y p) ∧
    ((∀ x ∈ F, ∀ y ∈ F, ∑ p, (τ x p - τ y p) * y p ≤ β * ∑ p, τ x p * x p) →
      ∀ x ∈ F, ∀ y ∈ F, ∑ p, τ x p * y p ≤ 1 * ∑ p, τ y p * y p + β * ∑ p, τ x p * x p) := by sorry

end CarbonPricingTraffic
