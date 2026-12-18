-- Prove2me | Theorems.hex_8a.hex_1d.Thm_CarbonPricingTraffic_lemma_5_6_price_in_interval
-- name    : CarbonPricingTraffic.lemma_5_6_price_in_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:26.887072+00:00
-- url     : https://prove2.me/theorems/8a1d5131-dd65-5f8a-a9b8-b0b41206fc74
-- title:
--   Lemma 5.6 (proof): market equilibrium prices lie in $[\underline\lambda,\overline\lambda]$
-- statement:
--   Let $WE(\lambda)$ be the set of Wardrop equilibria at price $\lambda$ and $G$ the total externality, and define
--   $$
--   L([0,B])=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\le B\},\qquad L([B,\infty))=\{\lambda\ge0\mid\exists x\in WE(\lambda):G(x)\ge B\}.
--   $$
--   Let $\lambda_{\mathrm{lo}}$ be a lower bound of $L([0,B])$, and let $\lambda_{\mathrm{hi}}\ge0$ be an upper bound of $L([B,\infty))$. For instance, take $\lambda_{\mathrm{lo}}=\underline\lambda=\min L([0,B])$ and $\lambda_{\mathrm{hi}}=\overline\lambda=\sup\bigl(L([B,\infty))\cup\{0\}\bigr)$ from Lemma 5.6. If $(x,\lambda)$ is a market equilibrium, i.e.
--   $$
--   \lambda\ge0,\quad x\in WE(\lambda),\quad G(x)\le B,\quad\lambda\,(G(x)-B)=0,
--   $$
--   then $\lambda_{\mathrm{lo}}\le\lambda\le\lambda_{\mathrm{hi}}$.
--
--   This is the first direction of Lemma 5.6: every market equilibrium price lies in $[\underline\lambda,\overline\lambda]$. The upper bound uses complementarity. Either $\lambda=0$, or $G(x)=B$ and hence $\lambda\in L([B,\infty))$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.6, p. 34 (first direction)

import Mathlib

namespace CarbonPricingTraffic

/-- **First direction of the proof of Lemma 5.6** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34). Let `λ_lo` be a lower bound of
`L([0,B]) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ B}` and let `λ_hi ≥ 0` be an upper bound of
`L([B,∞)) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≥ B}` (as for `λ_hi = sup(L([B,∞)) ∪ {0})`). If `(x, λ)` is a
market equilibrium (`λ ≥ 0`, `x ∈ WE(λ)`, `G(x) ≤ B`, `λ (G(x) - B) = 0`), then
`λ_lo ≤ λ ≤ λ_hi`. -/
theorem lemma_5_6_price_in_interval {X : Type} (WE : ℝ → Set X) (G : X → ℝ) (B llo lhi : ℝ)
    (hlo : ∀ l, 0 ≤ l → ∀ x ∈ WE l, G x ≤ B → llo ≤ l)
    (hhi0 : 0 ≤ lhi) (hhi : ∀ l, 0 ≤ l → ∀ x ∈ WE l, B ≤ G x → l ≤ lhi)
    (l : ℝ) (x : X) (hl : 0 ≤ l) (hx : x ∈ WE l) (hGB : G x ≤ B) (hcs : l * (G x - B) = 0) :
    llo ≤ l ∧ l ≤ lhi := by sorry

end CarbonPricingTraffic
