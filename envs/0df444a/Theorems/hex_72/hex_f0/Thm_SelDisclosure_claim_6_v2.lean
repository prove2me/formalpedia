-- Prove2me | Theorems.hex_72.hex_f0.Thm_SelDisclosure_claim_6_v2
-- name    : SelDisclosure.claim_6_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:35:41.975739+00:00
-- url     : https://prove2.me/theorems/72f021a4-d7d4-5c9b-8d75-05f0867e9d91
-- title:
--   Claim 6 — payoffs converge in probability to full information as Var[μ] → 0 (corrected: proved form, distinct f_j)
-- statement:
--   **Claim 6 (as proved in Appendix D.2).** Let $\mathcal G_1,\mathcal G_2,\dots$ be main-text games with the same states, prior and generating distributions $f_1,\dots,f_J$, with $f_j\ne f_k$ whenever $\theta_j\ne\theta_k$, whose data-mass densities $g_l$ have a common mean $\bar\mu$ and variances $\mathrm{Var}_{g_l}[\mu]\to0$. Then in their imitation equilibria the payoff of each state converges in probability to its full-information payoff: for every state $\theta_k$ and $\delta>0$, $\Pr_{\mu\sim g_l}\big[|\hat u^l_k(\mu)-\theta_k|>\delta\big]\to0$.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - correction: as Var[μ] → 0, û_j(μ) → θ_j for all μ f_j ∈ 𝒯 (pointwise) → for a sequence of densities g_l with a common mean and Var_{g_l}[μ] → 0 and f_j ≠ f_k whenever θ_j ≠ θ_k: Pr_{μ∼g_l}[|û^l_k(μ) − θ_k| > δ] → 0 for every k and δ > 0; reason: the pointwise reading is false at μ = 0 (the empty dataset is shared by all states, so û_j(0) is the same for every j); Appendix D.2 (PDF 45–46) proves convergence in probability for a fixed-mean sequence and divides by μ̄(1 − B) − Δ with B = max_{j≠k} 1/r_j(k) < 1, i.e. pairwise distinct f_j; two states with θ_j = θ_k and f_j = f_k have the same datasets and the same full-information payoff, so they act as one state and the proof applies after merging them; excluded cases: f_j = f_k for some j, k with θ_j ≠ θ_k (then the two states are observationally identical, û_j = û_k, and the claim fails); see DISPROOF.md
--   - encoding: Var[μ] → 0 → a sequence of main-text games G_l whose densities satisfy ∫ μ g_l = μ̄ and ∫ (μ − μ̄)² g_l → 0; reason: the limit is over data-mass distributions, each satisfying the standing assumptions; the integrands are bounded on [0,1], where g_l lives
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq_v2`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`); reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset, and clause (b) at $\mu=0$ would force $\hat u_j(0)=\theta_1$ for all $j$; excluded cases: none (the types with $\mu=0$ have prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.claim_6`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 6, p. 19 (PDF 20), proved form in Appendix D.2, pp. 44–45 (PDF 45–46)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 6** (Gao, arXiv:2204.07191v3, Claim 6, p. 19 (PDF 20), in the form proved in
Appendix D.2, pp. 44–45 (PDF 45–46); corrected). Let `G_1, G_2, …` be main-text games that
share the states, the prior and the generating distributions `f_j` (`f_j ≠ f_k` whenever
`θ_j ≠ θ_k`), and
whose data-mass densities `g_l` have a common mean `μ̄` and variances `Var_{g_l}[μ] → 0`. Then
in their imitation equilibria every state's payoff converges in probability to the
full-information payoff: for every state `θ_k` and `δ > 0`,
`Pr_{μ ∼ g_l}[|û^l_k(μ) − θ_k| > δ] → 0`.

**Formalization Note (v2).** Every game `G_l` is assumed regular (`Regular`) and the equilibrium
notion is `IsImitationEq_v2`. Supersedes `claim_6`. -/
theorem claim_6_v2 {J : ℕ} {D : Type*} [Fintype D] (Gs : ℕ → Game J D)
    (hGs : ∀ l, MainTextData (Gs l)) (hreg : ∀ l, Regular (Gs l))
    (hθ : ∀ l, (Gs l).θ = (Gs 0).θ) (hp : ∀ l, (Gs l).prior = (Gs 0).prior)
    (hf : ∀ l, (Gs l).f = (Gs 0).f) (hdist : ∀ j k : Fin J, (Gs 0).θ j ≠ (Gs 0).θ k → (Gs 0).f j ≠ (Gs 0).f k)
    (μbar : ℝ) (hmean : ∀ l j, ∫ μ, μ * (Gs l).g j μ = μbar)
    (hvar : ∀ j, Tendsto (fun l => ∫ μ, (μ - μbar) ^ 2 * (Gs l).g j μ) atTop (𝓝 0))
    (σs : ℕ → Kernel (ℝ × Fin J) (D → ℝ)) (βs : ℕ → (D → ℝ) → Fin J → ℝ)
    (hσ : ∀ l, IsImitationEq_v2 (Gs l) (σs l) (βs l)) :
    ∀ k : Fin J, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun l => (volume.withDensity (fun μ => ENNReal.ofReal ((Gs l).g k μ)))
        {μ | δ < |uhat (Gs l) (βs l) k μ - (Gs 0).θ k|}) atTop (𝓝 0) := by sorry

end SelDisclosure
