-- Prove2me | Theorems.hex_53.hex_5e.Thm_SelDisclosure_claim_7
-- name    : SelDisclosure.claim_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:46.677375+00:00
-- url     : https://prove2.me/theorems/535e2040-a318-553b-be3e-7e4ca3c25498
-- title:
--   Claim 7 — raising one state's prior pulls every payoff towards that state (corrected: lost prime)
-- statement:
--   **Claim 7.** Let $\mathcal G'$ differ from the main-text game $\mathcal G$ only in the prior: $\beta_0'(\theta_j)>\beta_0(\theta_j)$ and $\beta_0(\theta_k)/\beta_0(\theta_{k'})=\beta_0'(\theta_k)/\beta_0'(\theta_{k'})$ for all other $k,k'$ (the other states are rescaled by a common factor $c>0$). If $\hat{\mathbf u},\hat{\mathbf u}'$ are the imitation equilibrium outcomes of $\mathcal G,\mathcal G'$, then for every state $\theta_{j'}$ and $\mu\in[0,1]$: $\hat u_{j'}(\mu)\ge\hat u'_{j'}(\mu)$ whenever $\hat u_{j'}(\mu)\ge\theta_j$, and $\hat u_{j'}(\mu)\le\hat u'_{j'}(\mu)$ whenever $\hat u_{j'}(\mu)\le\theta_j$.
--
--   Differences from the source:
--   - correction: û_j'(μ) ≥ û_j'(μ) whenever û_j'(μ) ≥ θ_j, and û_j'(μ) ≤ û_j'(μ) whenever û_j'(μ) ≤ θ_j (a prime is lost) → û'_j'(μ) ≤ û_j'(μ) whenever û_j'(μ) ≥ θ_j, and û_j'(μ) ≤ û'_j'(μ) whenever û_j'(μ) ≤ θ_j; reason: typo: the paragraph before the claim (PDF 20) says raising β₀(θ_j) decreases the payoffs of types that originally achieved û_j(μ) ≥ θ_j and increases them if originally û_j(μ) ≤ θ_j; the printed inequalities compare a quantity with itself; excluded cases: none
--   - generalization: β₀(θ_k)/β₀(θ_k') = β₀'(θ_k)/β₀'(θ_k') for all other k, k' → β₀'(θ_k) = c · β₀(θ_k) for all k ≠ j with some c > 0; reason: equivalent when the other states have positive prior (the ratio form needs this to be defined); the proportional form also admits states of prior zero, where the printed ratios are undefined, and specializes to the source otherwise
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 7 and the preceding paragraph, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 7** (Gao, arXiv:2204.07191v3, Claim 7 and the paragraph before it, p. 19
(PDF 20); lost prime restored). Let `G'` differ from the main-text game `G` only in its prior:
`β₀'(θ_j) > β₀(θ_j)` and the other states are rescaled proportionally,
`β₀'(θ_k) = c · β₀(θ_k)` for `k ≠ j` (so `β₀(θ_k)/β₀(θ_{k'}) = β₀'(θ_k)/β₀'(θ_{k'})`). If `û` and
`û'` are the imitation equilibrium outcomes of `G` and `G'`, then for every state `θ_{j'}` and
`μ ∈ [0,1]`: `û_{j'}(μ) ≥ û'_{j'}(μ)` whenever `û_{j'}(μ) ≥ θ_j`, and `û_{j'}(μ) ≤ û'_{j'}(μ)`
whenever `û_{j'}(μ) ≤ θ_j`. -/
theorem claim_7 {J : ℕ} {D : Type*} [Fintype D] (G G' : Game J D) (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hf : G'.f = G.f) (hg : G'.g = G.g)
    (j : Fin J) (hj : G.prior j < G'.prior j) (c : ℝ) (hc : 0 < c)
    (hprop : ∀ k, k ≠ j → G'.prior k = c * G.prior k)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    ∀ j' : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (G.θ j ≤ uhat G β j' μ → uhat G' β' j' μ ≤ uhat G β j' μ) ∧
      (uhat G β j' μ ≤ G.θ j → uhat G β j' μ ≤ uhat G' β' j' μ) := by sorry

end SelDisclosure
