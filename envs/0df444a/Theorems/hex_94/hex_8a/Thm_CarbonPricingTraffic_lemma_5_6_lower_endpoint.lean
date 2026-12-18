-- Prove2me | Theorems.hex_94.hex_8a.Thm_CarbonPricingTraffic_lemma_5_6_lower_endpoint
-- name    : CarbonPricingTraffic.lemma_5_6_lower_endpoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:37.42547+00:00
-- url     : https://prove2.me/theorems/948a53de-e066-532e-8c7b-a9d9b13a7404
-- title:
--   Lemma 5.6 (proof): the lower endpoint $\underline\lambda$ lies in $L([B,\infty))$
-- statement:
--   Let $WE(\lambda)$ be the set of Wardrop equilibria at price $\lambda$, let $G$ be the total externality, let $B$ be the budget, and set
--   $$
--   L([0,B])=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\le B\},\qquad L([B,\infty))=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\ge B\}.
--   $$
--   Assume:
--
--   1. $WE(\lambda)\neq\emptyset$ for every $\lambda\ge0$;
--   2. $L([B,\infty))$ is closed, as in Claim 5.1;
--   3. $\lambda_{\mathrm{lo}}>0$ is a lower bound of $L([0,B])$.
--
--   Then $(0,\lambda_{\mathrm{lo}})\subseteq L([B,\infty))$, and moreover $\lambda_{\mathrm{lo}}\in L([B,\infty))$: some $z\in WE(\lambda_{\mathrm{lo}})$ satisfies $G(z)\ge B$.
--
--   This is the case $\lambda=\underline\lambda>0$ in the second direction of the proof of Lemma 5.6. It shows that the left endpoint $\underline\lambda=\min L([0,B])$ admits an equilibrium on both sides of the budget, so $\underline\lambda$ is itself a market-equilibrium price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.6, p. 34 (case lambda = underline-lambda > 0)

import Mathlib

namespace CarbonPricingTraffic

/-- **The lower-endpoint case in the proof of Lemma 5.6** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34). Assume `WE(λ) ≠ ∅` for all
`λ ≥ 0`, and that `L([B,∞)) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≥ B}` is closed (Claim 5.1). Let
`λ_lo > 0` be a lower bound of `L([0,B]) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ B}`. Then every price
`λ ∈ (0, λ_lo)` lies in `L([B,∞))`, and hence so does `λ_lo`: there is `z ∈ WE(λ_lo)` with
`G(z) ≥ B`. -/
theorem lemma_5_6_lower_endpoint {X : Type} (WE : ℝ → Set X) (G : X → ℝ) (B llo : ℝ)
    (hne : ∀ l, 0 ≤ l → (WE l).Nonempty)
    (hclosed : IsClosed {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x})
    (hlo : ∀ l, 0 ≤ l → ∀ x ∈ WE l, G x ≤ B → llo ≤ l) (hpos : 0 < llo) :
    Set.Ioo 0 llo ⊆ {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ∧
    ∃ z ∈ WE llo, B ≤ G z := by sorry

end CarbonPricingTraffic
