-- Prove2me | Theorems.hex_4c.hex_51.Thm_SelDisclosure_proposition_2
-- name    : SelDisclosure.proposition_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:47.143483+00:00
-- url     : https://prove2.me/theorems/4c51f3b0-c233-5b9c-8843-7b5f35eb18ca
-- title:
--   Proposition 2 — sufficiency of the distinguishability factors r_j(k)
-- statement:
--   **Proposition 2 (Sufficiency).** Two main-text games $\mathcal G$ and $\mathcal G'$ that share the state space $\Theta$, the prior $\beta_0$ and the data-mass distribution $G$, possibly with different outcome sets $\mathcal D,\mathcal D'$ and generating distributions $\{f_j\},\{f'_j\}$, yield the same imitation equilibrium outcome if $r_j(k)=\max_d f_k(d)/f_j(d)$ equals $r'_j(k)=\max_{d'}f'_k(d')/f'_j(d')$ for all $j,k$: $\hat u_j(\mu)=\hat u'_j(\mu)$ for all $\mu\in[0,1]$ and all $j$.
--
--   Differences from the source:
--   - reading: the two games must yield the same outcome → their imitation equilibrium outcomes coincide as functions of the type (μ, j); reason: the proposition is stated for the imitation equilibrium characterized in Section 3 (PDF 14–15); outcomes of other PBE are not unique (PDF 7–8); datasets of the two games live in different spaces, so outcomes are compared on (μ, j)
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 2, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

/-- **Proposition 2** (Sufficiency; Gao, arXiv:2204.07191v3, Proposition 2, p. 13 (PDF 14)).
Two disclosure games `G = 𝒢(Θ, 𝒟, β₀, {f_j}, G)` and `G' = 𝒢(Θ, 𝒟', β₀, {f'_j}, G)` with the
same states, prior and data-mass distribution, possibly different outcome sets and generating
distributions, but the same distinguishability factors `r_j(k) = r'_j(k)` for all `j, k`, have
the same imitation equilibrium outcome: `û_j(μ) = û'_j(μ)` for all `μ ∈ [0,1]` and all `j`. -/
theorem proposition_2 {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G.f j k = distFactor G'.f j k)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by sorry

end SelDisclosure
