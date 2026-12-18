-- Prove2me | Theorems.hex_4a.hex_f2.Thm_CarbonPricingTraffic_market_price_interval_rational
-- name    : CarbonPricingTraffic.market_price_interval_rational
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:51:27.885035+00:00
-- url     : https://prove2.me/theorems/4af2069a-8d3f-54e5-924c-3c7d5bcba3dc
-- title:
--   Theorem 5.3: market equilibrium prices form a closed interval with rational endpoints
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with **rational** data: demands $d_i$, breakpoints $\sigma_{e,k}$, coefficients $a_{e,k},b_{e,k}$ of the separable, continuous, strictly increasing, piecewise affine travel times $\tau_e$, and credit charges $g_e\ge0$. Let $(B,g)$ be a feasible tradable credit scheme with a rational number $B\ge0$ of credits: some feasible flow $x$ has $G(x)=\sum_e g_ex_e\le B$. A price $\lambda$ is a *market equilibrium price* if there is a flow $x$ with
--   $$
--   \lambda\ge0,\qquad x\in WE(\lambda),\qquad G(x)\le B,\qquad \lambda\,(G(x)-B)=0 .
--   $$
--
--   **Claim.** There are a rational number $\lambda_{\mathrm{low}}$ and either a rational number $\lambda_{\mathrm{up}}$ or the symbol $\infty$ such that the set of market equilibrium prices equals
--   $$
--   [\lambda_{\mathrm{low}},\lambda_{\mathrm{up}}]\qquad\text{or}\qquad[\lambda_{\mathrm{low}},\infty),
--   $$
--   respectively.
--
--   This is the mathematical content of the second sentence of Theorem 5.3: "the market equilibrium prices form a closed interval". The rationality of the endpoints is what makes the interval exactly computable. Here $\lambda_{\mathrm{low}}$ is the minimal price implementing $B$ (Theorem 5.2), and $\lambda_{\mathrm{up}}$ is the largest price admitting an equilibrium with $G(x)\ge B$ (Lemma 5.6).
--
--   **Formalization Note.** The scheme's path charges are $g_{i,p}=\sum_{e\in p}g_e$ (`pathExt`). `hi = none` encodes the unbounded interval $[\lambda_{\mathrm{low}},\infty)$, and `hi = some h` encodes $[\lambda_{\mathrm{low}},h]$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.3 and its proof, p. 35; Lemma 5.6 and Claim 5.1, p. 34; Theorem 5.2, p. 32

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3, interval part** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Theorem 5.3 and its proof, p. 35, with Lemma 5.6, p. 34).
For a rational Section 5 network and a feasible tradable credit scheme `(B, g)` with `B ≥ 0`, the
set of market equilibrium prices is a closed interval `[λ_low, λ_up]` or `[λ_low, ∞)` whose
endpoints are rational numbers. -/
theorem market_price_interval_rational (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed)
    (hB : 0 ≤ B) (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) :
    ∃ (lo : ℚ) (hi : Option ℚ),
      {s : ℝ | (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
          D.toPANetwork.pathExt B s} =
        (match hi with
          | none => Set.Ici (lo : ℝ)
          | some h => Set.Icc (lo : ℝ) (h : ℝ)) := by sorry

end CarbonPricingTraffic
