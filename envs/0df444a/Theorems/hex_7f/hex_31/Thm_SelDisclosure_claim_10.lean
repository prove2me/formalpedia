-- Prove2me | Theorems.hex_7f.hex_31.Thm_SelDisclosure_claim_10
-- name    : SelDisclosure.claim_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:36.050925+00:00
-- url     : https://prove2.me/theorems/7f31d1e6-22e2-57ab-a8de-8e86ca2fd1e7
-- title:
--   Claim 10 — splintering the outcome space weakly improves the receiver's payoff
-- statement:
--   **Claim 10.** Splintering the outcome space weakly improves the receiver's expected payoff: if the experiment $\mathcal E'$ splinters $\mathcal E$ (Definition 5.1) and the main-text games are otherwise identical, the receiver's ex-ante expected utility in the imitation equilibrium under $\mathcal E'$ is at least that under $\mathcal E$.
--
--   Differences from the source:
--   - generalization: a partition {P_d}_{d∈𝒟} of 𝒟' (nonempty blocks) → any map π : 𝒟' → 𝒟 with Σ_{π(d')=d} f'_j(d') = f_j(d); empty blocks allowed; reason: an empty block only occurs for an outcome d with f_j(d) = 0 for every j; every partition in the source's sense is such a map
--   - encoding: the receiver's payoff E_{a,θ}[u_r(a)] with u_r single-peaked at the posterior mean → `eqReceiverPayoff`: ∫ u_r(E_{β(·|m)}[θ], θ) d(q ⊗ σ), with `IsReceiverUtility G ur` (differentiable, strictly single-peaked expected utility); reason: the receiver best-responds with the posterior mean; u_r is a parameter satisfying the standing assumption (pp. 4–5), not only squared loss
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 10 with Definition 5.1, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 10** (Gao, arXiv:2204.07191v3, Claim 10 with Definition 5.1, p. 21 (PDF 22)).
Splintering the outcome space weakly improves the receiver's expected payoff: if the experiment
`E' = (𝒟', {f'_j})` splinters `E = (𝒟, {f_j})` and the main-text games `G`, `G'` are otherwise
identical, the receiver's ex-ante expected utility in the imitation equilibrium of `G'` is at
least that in `G`. -/
theorem claim_10 {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] [DecidableEq D]
    (G : Game J D) (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hsplit : Splinters G.f G'.f)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    eqReceiverPayoff G ur σ β ≤ eqReceiverPayoff G' ur σ' β' := by sorry

end SelDisclosure
