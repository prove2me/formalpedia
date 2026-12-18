-- Prove2me | Theorems.hex_71.hex_26.Thm_CarbonPricingTraffic_corollary_4_3_sandwich
-- name    : CarbonPricingTraffic.corollary_4_3_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:19.281488+00:00
-- url     : https://prove2.me/theorems/7126f4d5-64f4-5ab0-9110-69193e2d1dca
-- title:
--   Corollary 4.3 (proof): $\Psi_j\le G_j\le(d_j+1)\Psi_j$
-- statement:
--   Let $K$ be a finite set of degrees $\kappa$ with $0\le\kappa\le d$. For each $\kappa\in K$ let $\Psi^{[\kappa]}(x)\ge0$ be the value at a flow $x$ of a nonnegative potential that is positively homogeneous of degree $\kappa+1$, so that Euler's identity gives
--   $$
--   \langle g^{[\kappa]}(x),x\rangle=(\kappa+1)\,\Psi^{[\kappa]}(x).
--   $$
--   Put $\Psi(x)=\sum_{\kappa\in K}\Psi^{[\kappa]}(x)$ (eq. (9)) and $G(x)=\sum_{\kappa\in K}\langle g^{[\kappa]}(x),x\rangle$. Then
--   $$
--   \Psi(x)\ \le\ G(x)\ \le\ (d+1)\,\Psi(x).
--   $$
--   Moreover, if $d\ge0$ and $G(x)<B''/(d+1)$, then $(d+1)\Psi(x)<B''$.
--
--   In the proof of Corollary 4.3, statement 2, the upper bound lets Theorem 4.1 be applied with the transformation $\alpha\Psi+\beta\leftarrow(d+1)\Psi$, whose sublevel constraint implies the budget constraint $G\le B''$. The last claim says that a flow strictly respecting $B''/(d+1)=B$ makes the resulting problem (P) strictly feasible, as Theorem 4.1 (iii) requires.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Corollary 4.3, statement 2, p. 24 (and eq. (9), p. 23)

import Mathlib

namespace CarbonPricingTraffic

/-- **Sandwich bound in the proof of Corollary 4.3, statement 2** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 24). Let `K ⊆ [0, d]` be a
finite set of degrees, `Ψ^[κ](x) ≥ 0` and `⟨g^[κ](x), x⟩ = (κ + 1) Ψ^[κ](x)` (Euler's identity for
degree `κ + 1`), `Ψ = ∑_κ Ψ^[κ]` (eq. (9)) and `G = ∑_κ ⟨g^[κ](x), x⟩`. Then
`Ψ ≤ G ≤ (d + 1) Ψ`. If moreover `G < B'' / (d + 1)`, then `(d + 1) Ψ < B''`, so problem (P) for
`α Ψ + β ← (d + 1) Ψ` and the budget `B''` is strictly feasible. -/
theorem corollary_4_3_sandwich {κs : Type} (K : Finset κs) (deg : κs → ℝ) (d : ℝ)
    (Ψk Gk : κs → ℝ) (hdeg : ∀ κ ∈ K, 0 ≤ deg κ ∧ deg κ ≤ d) (hΨ : ∀ κ ∈ K, 0 ≤ Ψk κ)
    (heuler : ∀ κ ∈ K, Gk κ = (deg κ + 1) * Ψk κ) :
    ∑ κ ∈ K, Ψk κ ≤ ∑ κ ∈ K, Gk κ ∧ ∑ κ ∈ K, Gk κ ≤ (d + 1) * ∑ κ ∈ K, Ψk κ ∧
    ∀ B'' : ℝ, ∑ κ ∈ K, Gk κ < B'' / (d + 1) → 0 ≤ d → (d + 1) * ∑ κ ∈ K, Ψk κ < B'' := by sorry

end CarbonPricingTraffic
