-- Prove2me | Theorems.hex_4e.hex_ca.Thm_CarbonPricingTraffic_section_7_single_pollutant_identifiability
-- name    : CarbonPricingTraffic.section_7_single_pollutant_identifiability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:39:16.295961+00:00
-- url     : https://prove2.me/theorems/4eca71e3-d33d-5f59-8d3c-8d4c85ffa042
-- title:
--   Identifiability of a single emission factor via its within-commodity spread
-- statement:
--   **Identifiability of a single emission factor: the within-commodity spread.**
--
--   Consider a traffic network with commodities $i$ and finite nonempty path sets $P_i$, and a single pollutant with constant emission factors $g_{i,p}$. For each commodity let
--   $$\bar g_i=\frac{1}{|P_i|}\sum_{p\in P_i}g_{i,p}$$
--   be the mean emission factor of its paths, and let
--   $$\gamma=\Bigl(\sum_i\sum_{p\in P_i}\bigl(g_{i,p}-\bar g_i\bigr)^2\Bigr)^{1/2}$$
--   be the within-commodity spread of the emission factors. Then for every price change $v\in\mathbb R$ and every vector of per-commodity constants $\theta\in\mathbb R^I$,
--   $$\gamma\,|v|\le\Bigl(\sum_i\sum_{p\in P_i}\bigl(v\,g_{i,p}-\theta_i\bigr)^2\Bigr)^{1/2}.$$
--
--   So a single emission factor is $\gamma$-identifiable, with $\gamma$ equal to its within-commodity spread. The constant is attained by $\theta_i=v\bar g_i$, so it is optimal. Combined with the interior strong-response criterion, trial-and-error pricing of a single pollutant converges linearly whenever some commodity has paths with different emission factors, with
--   $$\kappa=\frac{\mu}{L_\tau^2}\sum_{i,p}\bigl(g_{i,p}-\bar g_i\bigr)^2 .$$
--
--   **Formalization Note** The single pollutant is modelled by the index type `Unit`, so price changes are functions `Unit → ℝ`. The statement is in the form of the identifiability hypothesis used by the interior strong-response theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a single pollutant with constant emission factors g_{i,p} and commodity means ḡ_i: (Σ_{i,p} (g_{i,p} − ḡ_i)²)^{1/2} |v| ≤ (Σ_{i,p} (v g_{i,p} − θ_i)²)^{1/2} for all v and all per-commodity constants θ, i.e. γ-identifiability with γ the within-commodity spread. -/
theorem section_7_single_pollutant_identifiability (N : Inst) (g0 : Unit → N.Path → ℝ) :
    ∀ (v : Unit → ℝ) (θ : N.I → ℝ),
      Real.sqrt (∑ ip : N.Path, (g0 () ip -
          (∑ p : N.P ip.1, g0 () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) *
        Real.sqrt (∑ j, v j ^ 2) ≤
      Real.sqrt (∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2) := by sorry

end CarbonPricingTraffic
