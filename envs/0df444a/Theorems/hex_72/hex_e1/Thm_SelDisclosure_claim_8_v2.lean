-- Prove2me | Theorems.hex_72.hex_e1.Thm_SelDisclosure_claim_8_v2
-- name    : SelDisclosure.claim_8_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:36:14.74768+00:00
-- url     : https://prove2.me/theorems/72e1ffaf-d2d5-5810-8a06-b22840f95bb0
-- title:
--   Claim 8 — FOSD-higher state prior and FOSD-lower data mass raise every payoff
-- statement:
--   **Claim 8.** If two main-text disclosure games $\mathcal G$ and $\mathcal G'$ are identical except for their priors, with $\beta_0\le_{FOSD}\beta_0'$ (over the states) and $g\ge_{FOSD}g'$ (over the data mass), then their imitation equilibrium outcomes satisfy $\hat u_j(\mu)\le\hat u'_j(\mu)$ for every $\mu f_j\in\mathcal T$ with $\mu\in(0,1]$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - encoding: β₀ ≤_FOSD β₀' and g ≥_FOSD g' → CDF inequalities: Σ_{θ_j ≤ x} β₀' ≤ Σ_{θ_j ≤ x} β₀ and ∫_{−∞}^x g ≤ ∫_{−∞}^x g' for every real x; both games satisfy the main-text assumptions; reason: the standard definitions of first-order stochastic dominance; FOSD over states is with respect to the values θ_j
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`), and the outcome $\hat u_j(\mu)$ is asserted for $\mu\in(0,1]$; reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset; clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$, hence $\hat u_j(0)=\theta_1$ for all $j$, which contradicts continuity of $\hat u_j$ at $0$ whenever types with little data earn more than $\theta_1$; without it, $\hat u_j(0)$ is the posterior mean at the empty message, which is off path and not determined by the equilibrium; excluded cases: $\mu=0$ (a set of types of prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.claim_8`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 8, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_2c.hex_eb.Def_SelDisclosure_FOSDLeStates

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 8** (Gao, arXiv:2204.07191v3, Claim 8, p. 20 (PDF 21)). If two main-text disclosure
games `G` and `G'` are identical except for their priors, with `β₀ ≤_FOSD β₀'` over the states
and `g ≥_FOSD g'` over the data mass, then their imitation equilibrium outcomes satisfy
`û_j(μ) ≤ û'_j(μ)` for every `μ f_j ∈ 𝒯`.

**Formalization Note (v2).** The game is assumed regular (`Regular`: positive prior on every
state, pairwise distinct `f_j`, `g_j > 0` on `(0,1)`), the equilibrium notion is
`IsImitationEq_v2` (Definition 2.1(b) only for types with `μ ∈ (0,1]`), and outcomes are asserted
for `μ ∈ (0,1]`: the value `û_j(0)` is the posterior mean at the empty message, which an
equilibrium does not determine. Both games are assumed regular. Supersedes `claim_8`. -/
theorem claim_8_v2 {J : ℕ} {D : Type*} [Fintype D] (G G' : Game J D) (hG : MainTextData G)
    (hG' : MainTextData G') (hreg : Regular G) (hreg' : Regular G') (hθ : G'.θ = G.θ) (hf : G'.f = G.f)
    (hprior : FOSDLeStates G.θ G.prior G'.prior)
    (hmass : ∀ j, FOSDLeDensity (G'.g j) (G.g j))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq_v2 G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β j μ ≤ uhat G' β' j μ := by sorry

end SelDisclosure
