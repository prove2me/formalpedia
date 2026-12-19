-- Prove2me | Theorems.hex_4a.hex_aa.Thm_SelDisclosure_proposition_11_v2
-- name    : SelDisclosure.proposition_11_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T17:37:04.28596+00:00
-- url     : https://prove2.me/theorems/4aaa5cb9-4fd3-590a-b944-5064a6a7ac38
-- title:
--   Proposition 11 — merging outcomes outside S* leaves the imitation outcome unchanged
-- statement:
--   **Proposition 11 (Merging).** Let $\mathcal E^*=(\mathcal D^*,\{f^*_j\})$ and $S^*=\bigcup_{j<k}\arg\max_d f^*_k(d)/f^*_j(d)$. Merging all outcomes in $\mathcal D^*\setminus S^*$ into a single outcome does not change the imitation equilibrium outcome: in otherwise identical main-text games, $\hat u_j(\mu)$ is the same under $\mathcal E^*$ and under the merged experiment for all $\mu\in(0,1]$ and all $j$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - encoding: merging all outcomes in 𝒟* \ S* → the experiment on `Option S*` with f(some s) = f*(s) and f(none) = Σ_{d∉S*} f*(d); reason: one merged outcome, as the sentence after the proposition describes; if 𝒟* \ S* is empty the merged outcome has probability zero and changes no r_j(k)
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`), and the outcome $\hat u_j(\mu)$ is asserted for $\mu\in(0,1]$; reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset; clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$, hence $\hat u_j(0)=\theta_1$ for all $j$, which contradicts continuity of $\hat u_j$ at $0$ whenever types with little data earn more than $\theta_1$; without it, $\hat u_j(0)$ is the posterior mean at the empty message, which is off path and not determined by the equilibrium; excluded cases: $\mu=0$ (a set of types of prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.proposition_11`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 11, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

open Classical in
/-- **Proposition 11** (Merging; Gao, arXiv:2204.07191v3, Proposition 11, p. 22 (PDF 23)).
For an experiment `E* = (𝒟*, {f*_j})` with `S* = ⋃_{j<k} argmax_d f*_k(d)/f*_j(d)`, merging all
outcomes of `𝒟* \ S*` into one outcome does not change the imitation equilibrium outcome: if the
main-text game `G'` has the outcome space `S* ∪ {merged}` and generating distributions obtained
from `G` by that merge, and is otherwise identical to `G`, then `û'_j(μ) = û_j(μ)` for all
`μ ∈ [0,1]` and `j`.

**Formalization Note (v2).** The game is assumed regular (`Regular`: positive prior on every
state, pairwise distinct `f_j`, `g_j > 0` on `(0,1)`), the equilibrium notion is
`IsImitationEq_v2` (Definition 2.1(b) only for types with `μ ∈ (0,1]`), and outcomes are asserted
for `μ ∈ (0,1]`: the value `û_j(0)` is the posterior mean at the empty message, which an
equilibrium does not determine. Regularity of the merged game follows from that of `G` (an outcome
of `S*` separates each pair of distributions). Supersedes `proposition_11`. -/
theorem proposition_11_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) (G' : Game J (Option (pairArgmaxSet G.f)))
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hf : ∀ j o, G'.f j o = mergeOutside G.f (pairArgmaxSet G.f) j o)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (σ' : Kernel (ℝ × Fin J) (Option (pairArgmaxSet G.f) → ℝ))
    (β' : (Option (pairArgmaxSet G.f) → ℝ) → Fin J → ℝ) (hσ' : IsImitationEq_v2 G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by sorry

end SelDisclosure
