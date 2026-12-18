-- Prove2me | Theorems.hex_b7.hex_b6.Thm_SelDisclosure_lemma_19
-- name    : SelDisclosure.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:29.514+00:00
-- url     : https://prove2.me/theorems/b7b66aea-b058-5975-9c79-7f14942cfc3b
-- title:
--   Lemma 19 — lower pools of the imitation equilibrium are strictly worsening
-- statement:
--   **Lemma 19.** In an imitation equilibrium of the game with state-contingent data-mass densities $g_j$ continuous on $\mathbb R$, with $\{\tilde\mu_j(v)f_j\}$ the frontier of types achieving a payoff of at least $v$ and $\theta_i<v\le\theta_{i+1}$: for every collection of messages $M$,
--   $$\mathbb E_q[\theta\mid t\in U(M)\setminus U(\{\tilde\mu_jf_j\})]<v$$
--   whenever $U(M)\setminus U(\{\tilde\mu_jf_j\})$ has positive prior mass.
--
--   Differences from the source:
--   - encoding: a nonempty pool T → a pool of positive prior mass `0 < typeLaw G T`; reason: E_q[θ | t ∈ T] is undefined on a nonempty set of prior mass zero (e.g. a single type); only those undefined cases are excluded
--   - encoding: the frontier {μ̃_j(v) f_j} of types achieving payoff at least v → `frontier G β v` = {μ̂_j(v) f_j} with μ̂_j(v) = min{μ ∈ [0,1] : û_j(μ) ≥ v} (no message when no μ reaches v); reason: the least state-j mass achieving payoff v is the burden of proof by definition (p. 14)
--   - encoding: θ_i < v ≤ θ_{i+1} for some i → `(∃ i, θ_i < v) ∧ (∃ i, v ≤ θ_i)`; reason: equivalent, since the θ_j are weakly increasing
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Lemma 19, pp. 36–37 (PDF 37–38)

import Mathlib
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Lemma 19** (lower pools are strictly worsening; Gao, arXiv:2204.07191v3, Lemma 19,
pp. 36–37 (PDF 37–38)). In an imitation equilibrium of the game with continuous
state-contingent densities, with the frontier `{μ̃_j(v) f_j}` of types achieving payoff at least
`v`, `θ_i < v ≤ θ_{i+1}`: for every collection of messages `M`, if `U(M) \ U({μ̃_j f_j})` has
positive prior mass, then `E_q[θ | t ∈ U(M) \ U({μ̃_j f_j})] < v`. -/
theorem lemma_19 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : GeneralData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (v : ℝ) (hv : (∃ i : Fin J, G.θ i < v) ∧ ∃ i : Fin J, v ≤ G.θ i) (M : Set (D → ℝ))
    (hpos : 0 < typeLaw G (upperSet G M \ upperSet G (frontier G β v))) :
    poolValue G (upperSet G M \ upperSet G (frontier G β v)) < v := by sorry

end SelDisclosure
