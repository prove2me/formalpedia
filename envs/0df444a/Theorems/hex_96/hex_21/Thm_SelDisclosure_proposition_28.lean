-- Prove2me | Theorems.hex_96.hex_21.Thm_SelDisclosure_proposition_28
-- name    : SelDisclosure.proposition_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:43.654487+00:00
-- url     : https://prove2.me/theorems/9621a6ea-0656-57c2-b483-e9f0210e8c07
-- title:
--   Proposition 28 — large-N truth-leaning strategies are close to imitation strategies
-- statement:
--   **Proposition 28.** Suppose the finite-data games $\mathcal G_N$ converge to the main-text game $\mathcal G_\infty$ (Definition 6.1), let $\sigma^*_N$ be truth-leaning equilibria of $\mathcal G_N$ and $\sigma^*_\infty$ an imitation equilibrium of $\mathcal G_\infty$. Then for all $p^*,\rho,\delta,\eta>0$ there is $\underline N$ such that for all $N>\underline N$, conditional on the type $t\sim q_N$ having $|u_{\sigma^*_N}(t)-\theta_k|>\eta$ for all $k$, with probability at least $1-p^*$ the type sends a message (drawn from $\sigma^*_N(\cdot\mid t)$) within sup-norm distance $\delta$ of some $t_\infty\in\mathcal T_\infty$ that is on path in $\sigma^*_\infty$ and satisfies $|u_{\sigma^*_N}(t)-u_{\sigma^*_\infty}(t_\infty)|\le\rho$.
--
--   Differences from the source:
--   - reading: for all p*, ρ, η > 0 there is N(p*, η) … distance at most δ (δ unquantified) → for all p*, ρ, δ, η > 0 there is N₀ (depending on all four); reason: δ is free in the printed statement; the label N(p*, η) is notation (map note on prop-28)
--   - reading: t_∞ on path in σ*_∞ → the dataset of t_∞ is sent with positive probability by some type under σ*_∞; reason: on-path messages in Section 2.1 are those with σ*(m|t) > 0 for some t; imitation strategies mix over finitely many messages
--   - encoding: conditional probability at least 1 − p* → P(event and good message) ≥ (1 − p*) · P(event), probabilities over t ∼ q_N and m ∼ σ*_N(·|t); reason: multiplied out; when the event has probability zero the conditional statement is vacuous in the source as well
--   - reading: {G_N} converge to G_∞ → `IsLimitGame` (uniform convergence of the CDF of n/N, Definition 6.1 read through Appendix E); reason: Definition 6.1 is garbled; Appendix E uses sup_{n,j} |G^j_N(n) − G_j(n)| → 0
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 28, p. 50 (PDF 51)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

open Classical in
/-- **Proposition 28** (Gao, arXiv:2204.07191v3, Proposition 28, p. 50 (PDF 51)). Let the
main-text game `G` be the limit game of the finite-data games `𝒢_N` (`N ≥ 1`), let
`(σ*_N, β*_N)` be truth-leaning equilibria of `𝒢_N` and `(σ*_∞, β*_∞)` an imitation
equilibrium of `G`. For all `p*, ρ, δ, η > 0` there is `N̲` such that for all `N > N̲`,
conditional on the event that the type `t ∼ q_N` has `|u_{σ*_N}(t) − θ_k| > η` for every `k`,
with probability at least `1 − p*` the type sends a message `m ∼ σ*_N(·|t)` whose dataset
`m / N` lies within sup-norm distance `δ` of some `t_∞ ∈ 𝒯` that is on path in `σ*_∞` (sent with
positive probability by some type) and has `|u_{σ*_N}(t) − u_{σ*_∞}(t_∞)| ≤ ρ`.

The conditional probability is written multiplied out:
`P(good message ∧ event) ≥ (1 − p*) · P(event)`. -/
theorem proposition_28 {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (GN : ℕ → ℕ → ℝ) (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    ∀ p ρ δ η : ℝ, 0 < p → 0 < ρ → 0 < δ → 0 < η → ∃ N₀ : ℕ, ∀ N > N₀,
      (1 - p) * ∑ c ∈ (countTypes D N).filter
          (fun c => ∀ k, η < |finTypeOutcome G N (βN N) c - G.θ k|), finPrior G (GN N) c ≤
        ∑ c ∈ (countTypes D N).filter
            (fun c => ∀ k, η < |finTypeOutcome G N (βN N) c - G.θ k|),
          finPrior G (GN N) c *
            ∑ m ∈ (countTypes D N).filter (fun m => ∃ t : ℝ × Fin J,
                t.1 ∈ Set.Icc (0 : ℝ) 1 ∧
                (∃ t' : ℝ × Fin J, t'.1 ∈ Set.Icc (0 : ℝ) 1 ∧ σ t' {dataset G t} ≠ 0) ∧
                ‖(fun d => (m d : ℝ) / N) - dataset G t‖ ≤ δ ∧
                |finTypeOutcome G N (βN N) c - outcomeAt G β (dataset G t)| ≤ ρ),
              σN N c m := by sorry

end SelDisclosure
