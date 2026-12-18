-- Prove2me | Theorems.hex_d5.hex_d0.Thm_SelDisclosure_theorem_14
-- name    : SelDisclosure.theorem_14
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:56.041483+00:00
-- url     : https://prove2.me/theorems/d5d034bb-19ac-5b08-a2b9-41822356af8f
-- title:
--   Theorem 14 — truth-leaning outcomes of finite-data games converge to the imitation outcome
-- statement:
--   **Theorem 14.** Let $\mathcal G$ be the continuum game (main-text assumptions) and $\mathcal G_N$, $N\ge1$, the finite-data games with the same states, prior, outcome set and distributions $f_j$, in which the number of observations has law $G_N$ on $\{0,\dots,N\}$. If $\mathcal G$ is the limit game for $\mathcal G_1,\mathcal G_2,\dots$ (Definition 6.1), then the truth-leaning equilibrium outcomes of $\mathcal G_1,\mathcal G_2,\dots$ converge to the imitation equilibrium outcome of $\mathcal G$ (Definition 6.2): for every choice of truth-leaning equilibria $(\sigma_N,\beta_N)$ of $\mathcal G_N$ and every imitation equilibrium of $\mathcal G$, the extended outcomes $u_{\sigma_N}(t)$ (best posterior mean over the messages of $\mathcal G_N$ contained in $t$) converge to $u_{\sigma^*}(t)$ uniformly over $t\in\mathcal T$.
--
--   Differences from the source:
--   - reading: Definition 6.1: N G_N(n/N) →_unif G(μ) → uniform convergence of the CDF of n/N to G at the grid points: sup_{j, n ≤ N} |P_{G_N}(n' ≤ n) − G_j(n/N)| → 0; reason: the printed formula is garbled (it mixes the CDF G with a factor N); Appendix E (PDF 48) uses sup_{n,j} |G^j_N(n) − G_j(n)| → 0; the density reading implies this one
--   - reading: truth-leaning equilibrium of 𝒢_N (Section 2.1, after Hart et al. 2017) → an equilibrium of 𝒢_N that is the pointwise limit of equilibria (strategies and beliefs) of perturbed games with ε_t > 0, ε_{t|t} ∈ (0,1), ε → 0; reason: Section 2.1 defines it as the limit of equilibria of ε-perturbed games; the game is finite, so all modes of convergence agree
--   - encoding: the truth-leaning equilibrium outcomes converge to the imitation equilibrium outcome → for every sequence of truth-leaning equilibria (N ≥ 1) and every imitation equilibrium, TendstoUniformlyOn over {(μ, j) : μ ∈ [0,1]} of the extended outcomes; reason: Definition 6.2 (uniform convergence over types in 𝒯); truth-leaning outcomes of 𝒢_N and imitation outcomes of 𝒢 are unique, so quantifying over all of them adds no case
--   - encoding: outcome u_σ(t) = payoff of the best feasible message (max) → `outcomeAt`: supremum of E_{β(·|m)}[θ] over feasible m; reason: equal whenever the maximum exists, which sender optimality guarantees for every type
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 14 with Definitions 6.1–6.2, pp. 24–25 (PDF 25–26)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame

open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure

/-- **Theorem 14** (Gao, arXiv:2204.07191v3, Theorem 14, p. 25 (PDF 26), with Definitions 6.1
and 6.2). Let `G` be the continuum game (main-text assumptions) and let `𝒢_N`, `N ≥ 1`, be the
finite-data games with the same states, prior, outcomes and `f_j`, where the number of
observations has law `GN N` on `{0, …, N}`. If `G` is the limit game of the `𝒢_N`, then for
every choice of truth-leaning equilibria `(σ_N, β_N)` of `𝒢_N` and every imitation equilibrium
`(σ*, β*)` of `G`, the extended outcomes `u_{σ_N}(t)` converge to `u_{σ*}(t)` uniformly over the
types `t = μ f_j ∈ 𝒯`. -/
theorem theorem_14 {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (GN : ℕ → ℕ → ℝ) (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    TendstoUniformlyOn (fun N (t : ℝ × Fin J) => finOutcome G N (βN N) (dataset G t))
      (fun t => outcomeAt G β (dataset G t)) atTop {t | t.1 ∈ Set.Icc (0 : ℝ) 1} := by sorry

end SelDisclosure
