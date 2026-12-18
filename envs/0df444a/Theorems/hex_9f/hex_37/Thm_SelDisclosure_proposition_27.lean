-- Prove2me | Theorems.hex_9f.hex_37.Thm_SelDisclosure_proposition_27
-- name    : SelDisclosure.proposition_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:57.760738+00:00
-- url     : https://prove2.me/theorems/9f37b82c-49b4-591a-ba39-adf409c248a8
-- title:
--   Proposition 27 — more distinguishable data never hurt the receiver
-- statement:
--   **Proposition 27.** Suppose two main-text games $\mathcal G$ and $\mathcal G'$ are identical except for their outcome spaces $\mathcal D,\mathcal D'$ and generating distributions $\{f_j\},\{f'_j\}$, with imitation equilibria $\sigma^*,\sigma^{*\prime}$. If $r_j(k)\ge r'_j(k)$ for all $j,k$, then the receiver's ex-ante expected utility is (weakly) greater under $\sigma^*$ than under $\sigma^{*\prime}$.
--
--   Differences from the source:
--   - reading: the receiver's payoff is greater under σ* than under σ*' → weakly greater (≥); reason: the proof concludes 'at least a weak improvement' (PDF 47), and equality holds when r = r' (Proposition 2)
--   - encoding: the receiver's payoff E_{a,θ}[u_r(a)] with u_r single-peaked at the posterior mean → `eqReceiverPayoff`: ∫ u_r(E_{β(·|m)}[θ], θ) d(q ⊗ σ), with `IsReceiverUtility G ur` (differentiable, strictly single-peaked expected utility); reason: the receiver best-responds with the posterior mean; u_r is a parameter satisfying the standing assumption (pp. 4–5), not only squared loss
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 27, p. 45 (PDF 46)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Proposition 27** (Gao, arXiv:2204.07191v3, Proposition 27, p. 45 (PDF 46)). Let the
main-text games `G` and `G'` be identical except for their outcome spaces `𝒟, 𝒟'` and
generating distributions `{f_j}, {f'_j}`. If `r_j(k) ≥ r'_j(k)` for all `j, k`, then the
receiver's ex-ante expected utility in the imitation equilibrium of `G` is (weakly) greater than
in the imitation equilibrium of `G'`. -/
theorem proposition_27 {J : ℕ} {D D' : Type*} [Fintype D] [Fintype D'] (G : Game J D)
    (G' : Game J D') (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hr : ∀ j k, distFactor G'.f j k ≤ distFactor G.f j k)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D' → ℝ)) (β' : (D' → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β') :
    eqReceiverPayoff G' ur σ' β' ≤ eqReceiverPayoff G ur σ β := by sorry

end SelDisclosure
