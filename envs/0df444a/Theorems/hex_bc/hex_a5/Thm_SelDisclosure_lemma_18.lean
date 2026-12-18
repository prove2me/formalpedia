-- Prove2me | Theorems.hex_bc.hex_a5.Thm_SelDisclosure_lemma_18
-- name    : SelDisclosure.lemma_18
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:42.030489+00:00
-- url     : https://prove2.me/theorems/bca50707-d2d7-5931-94a5-e8d936e84c46
-- title:
--   Lemma 18 — upper pools of the imitation equilibrium are weakly improving (corrected: frontier notation)
-- statement:
--   **Lemma 18.** In an imitation equilibrium of the game with state-contingent data-mass densities $g_j$ continuous on $\mathbb R$ (Theorem 15's setting), let $\{\tilde\mu_j(v)f_j\}_{j=1}^J$ be the frontier of types achieving a payoff of at least $v$, where $\theta_i<v\le\theta_{i+1}$ for some $i$. Then for every collection of messages $M$,
--   $$\mathbb E_q[\theta\mid t\in U(\{\tilde\mu_jf_j\})\setminus U(M)]\ge v$$
--   whenever $U(\{\tilde\mu_jf_j\})\setminus U(M)$ has positive prior mass.
--
--   Differences from the source:
--   - correction: display: E_q[θ | t ∈ U({μ_j f_j}) \ U(M)] → the frontier {μ̃_j(v) f_j} in the display; reason: notation typo: the hypothesis and the nonemptiness clause both use the frontier {μ̃_j f_j}, and the proof sets T(v, M) = U({μ̃_j f_j}) \ U(M) (PDF 36); excluded cases: none
--   - encoding: a nonempty pool T → a pool of positive prior mass `0 < typeLaw G T`; reason: E_q[θ | t ∈ T] is undefined on a nonempty set of prior mass zero (e.g. a single type); only those undefined cases are excluded
--   - encoding: the frontier {μ̃_j(v) f_j} of types achieving payoff at least v → `frontier G β v` = {μ̂_j(v) f_j} with μ̂_j(v) = min{μ ∈ [0,1] : û_j(μ) ≥ v} (no message when no μ reaches v); reason: the least state-j mass achieving payoff v is the burden of proof by definition (p. 14)
--   - encoding: θ_i < v ≤ θ_{i+1} for some i → `(∃ i, θ_i < v) ∧ (∃ i, v ≤ θ_i)`; reason: equivalent, since the θ_j are weakly increasing
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Lemma 18, p. 35 (PDF 36)

import Mathlib
import Definitions.hex_d6.hex_21.Def_SelDisclosure_GeneralData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden
import Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Lemma 18** (upper pools are weakly improving; Gao, arXiv:2204.07191v3, Lemma 18,
p. 35 (PDF 36)). In an imitation equilibrium of the game with continuous state-contingent
densities (Theorem 15's setting), let `{μ̃_j(v) f_j}` be the frontier of types achieving a payoff
of at least `v`, where `θ_i < v ≤ θ_{i+1}` for some `i`. For every collection of messages `M`,
if `U({μ̃_j f_j}) \ U(M)` has positive prior mass, then `E_q[θ | t ∈ U({μ̃_j f_j}) \ U(M)] ≥ v`.

The frontier is `frontier G β v = {μ̂_j(v) f_j}` with `μ̂_j(v) = min{μ : û_j(μ) ≥ v}`, the least
mass of state-`j` data achieving payoff `v`. -/
theorem lemma_18 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : GeneralData G)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (v : ℝ) (hv : (∃ i : Fin J, G.θ i < v) ∧ ∃ i : Fin J, v ≤ G.θ i) (M : Set (D → ℝ))
    (hpos : 0 < typeLaw G (upperSet G (frontier G β v) \ upperSet G M)) :
    v ≤ poolValue G (upperSet G (frontier G β v) \ upperSet G M) := by sorry

end SelDisclosure
