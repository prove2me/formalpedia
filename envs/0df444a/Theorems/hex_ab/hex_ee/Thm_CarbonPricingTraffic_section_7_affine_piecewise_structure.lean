-- Prove2me | Theorems.hex_ab.hex_ee.Thm_CarbonPricingTraffic_section_7_affine_piecewise_structure
-- name    : CarbonPricingTraffic.section_7_affine_piecewise_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:49:27.589437+00:00
-- url     : https://prove2.me/theorems/abee2744-5766-572e-abd5-49d2fd22eb35
-- title:
--   Affine travel times: equilibrium and emission are piecewise affine in the price with at most $2^{|P|}$ pieces
-- statement:
--   This result gives the piecewise-affine structure behind the paper's output-polynomial algorithms (Lemma 5.4 and the active supports (12)–(13) of Section 5) beyond separable piecewise-affine travel times, as Section 7 asks for.
--
--   **Setting.** Consider a traffic network with commodities $i \in I$, path sets $\mathcal P_i$ and demands $d_i > 0$. The travel times are affine,
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   for an arbitrary real matrix $A$. There is one pollutant with constant path factors $g_p$, and the priced cost at carbon price $\lambda$ is $c^\lambda_p(x) = \tau_p(x) + \lambda g_p$.
--
--   Assume that for every $\lambda \ge 0$ the Wardrop equilibrium $x(\lambda)$ exists and is unique. Let $S(\lambda)$ be its tight support, the set of paths that are cheapest for their commodity at $x(\lambda)$, and let
--
--   $$
--   G(\lambda) = \sum_p g_p\, x_p(\lambda)
--   $$
--
--   be the total emission.
--
--   **Claim.** There is a family $\mathcal F$ of at most $2^{|\mathcal P|}$ path sets with the following properties.
--
--   1. Every tight support $S(\lambda)$, $\lambda \ge 0$, belongs to $\mathcal F$.
--   2. For each $S_0 \in \mathcal F$, the price set $\Lambda(S_0) = \{\lambda \ge 0 : S(\lambda) = S_0\}$ is convex.
--   3. Both $x$ and $G$ are affine on $\Lambda(S_0)$: for $\lambda_1, \lambda_2 \in \Lambda(S_0)$ and $\mu \in [0,1]$,
--   $$
--   x\bigl(\mu\lambda_1 + (1-\mu)\lambda_2\bigr) = \mu\, x(\lambda_1) + (1-\mu)\, x(\lambda_2), \qquad
--   G\bigl(\mu\lambda_1 + (1-\mu)\lambda_2\bigr) = \mu\, G(\lambda_1) + (1-\mu)\, G(\lambda_2).
--   $$
--
--   So $[0,\infty)$ splits into at most $2^{|\mathcal P|}$ intervals, and on each of them the equilibrium and its emission move affinely with the price. Computing the price–emission curve therefore reduces to finding the breakpoints between consecutive support intervals, as in the separable case.
--
--
--   **Citation note.** The page numbers in the Lean docstring are off: in arXiv:2508.09280v2 the active supports (12)–(13) and Lemma 5.3 are on p. 29, and Lemma 5.4 and (14) are on p. 30.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.4 (p. 30) and active supports (12)-(13) (p. 29); Section 7 (p. 40), extension of the algorithms beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times: the equilibrium and its total emission are piecewise affine in the
price, with at most `2^|P|` pieces** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Lemma 5.4, p. 33, and the active supports (12)–(13),
pp. 32–33, which give the output-polynomial algorithms of Section 5 for separable piecewise-affine
travel times; Section 7, p. 40, extending the algorithms beyond that class). Let the travel times
be affine, `τ_p(x) = ∑_q A_{p,q} x_q + b_p`, the externality factors constant, and suppose that
for every price `λ ≥ 0` the Wardrop equilibrium `x(λ)` is unique. Let `S(λ)` be its tight support
(the paths cheapest for their commodity at `x(λ)`) and `G(λ) = ∑_p g_p x_p(λ)` the total
emission. Then there is a family `F` of at most `2^|P|` path sets such that
1. every `S(λ)`, `λ ≥ 0`, belongs to `F`;
2. for each `S₀ ∈ F` the price set `{λ ≥ 0 | S(λ) = S₀}` is convex, and both `x` and `G` are
   affine on it. -/
theorem section_7_affine_piecewise_structure (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (xf : ℝ → N.Flow) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    let S : ℝ → Set N.Path := fun l =>
      {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
    let G : ℝ → ℝ := fun l => ∑ p, g0 p * xf l p
    (∀ l, 0 ≤ l → xf l ∈ N.WE1 τ g0 l) → (∀ l, 0 ≤ l → ∀ y ∈ N.WE1 τ g0 l, y = xf l) →
    ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧
      (∀ l, 0 ≤ l → S l ∈ F) ∧
      ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
        S (μ * l₁ + (1 - μ) * l₂) = S₀ ∧
        xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
        G (μ * l₁ + (1 - μ) * l₂) = μ * G l₁ + (1 - μ) * G l₂ := by sorry

end CarbonPricingTraffic
