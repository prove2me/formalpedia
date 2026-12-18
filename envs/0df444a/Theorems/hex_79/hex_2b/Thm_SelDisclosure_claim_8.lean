-- Prove2me | Theorems.hex_79.hex_2b.Thm_SelDisclosure_claim_8
-- name    : SelDisclosure.claim_8
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:57.946162+00:00
-- url     : https://prove2.me/theorems/792b9189-0cd1-53d9-b7d2-ce2f0535fba2
-- title:
--   Claim 8 — FOSD-higher state prior and FOSD-lower data mass raise every payoff
-- statement:
--   **Claim 8.** If two main-text disclosure games $\mathcal G$ and $\mathcal G'$ are identical except for their priors, with $\beta_0\le_{FOSD}\beta_0'$ (over the states) and $g\ge_{FOSD}g'$ (over the data mass), then their imitation equilibrium outcomes satisfy $\hat u_j(\mu)\le\hat u'_j(\mu)$ for every $\mu f_j\in\mathcal T$.
--
--   Differences from the source:
--   - encoding: β₀ ≤_FOSD β₀' and g ≥_FOSD g' → CDF inequalities: Σ_{θ_j ≤ x} β₀' ≤ Σ_{θ_j ≤ x} β₀ and ∫_{−∞}^x g ≤ ∫_{−∞}^x g' for every real x; both games satisfy the main-text assumptions; reason: the standard definitions of first-order stochastic dominance; FOSD over states is with respect to the values θ_j
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 8, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_2c.hex_eb.Def_SelDisclosure_FOSDLeStates

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 8** (Gao, arXiv:2204.07191v3, Claim 8, p. 20 (PDF 21)). If two main-text disclosure
games `G` and `G'` are identical except for their priors, with `β₀ ≤_FOSD β₀'` over the states
and `g ≥_FOSD g'` over the data mass, then their imitation equilibrium outcomes satisfy
`û_j(μ) ≤ û'_j(μ)` for every `μ f_j ∈ 𝒯`. -/
theorem claim_8 {J : ℕ} {D : Type*} [Fintype D] (G G' : Game J D) (hG : MainTextData G)
    (hG' : MainTextData G') (hθ : G'.θ = G.θ) (hf : G'.f = G.f)
    (hprior : FOSDLeStates G.θ G.prior G'.prior)
    (hmass : ∀ j, FOSDLeDensity (G'.g j) (G.g j))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ ≤ uhat G' β' j μ := by sorry

end SelDisclosure
