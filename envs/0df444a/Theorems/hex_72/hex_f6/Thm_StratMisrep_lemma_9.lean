-- Prove2me | Theorems.hex_72.hex_f6.Thm_StratMisrep_lemma_9
-- name    : StratMisrep.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:17.211714+00:00
-- url     : https://prove2.me/theorems/72f6e48f-c9b8-5ad8-a040-78dd583baa03
-- title:
--   Lemma 9 — the no-effort allocation $Q_n$ has $n\,E[\theta Q_n]\ge\bar\theta-\epsilon$ for large $n$
-- statement:
--   Let $k = 1$ and assume Assumption 1. For every $\epsilon > 0$ there is $N_1$ such that for every $n \ge N_1$, $n \cdot E_{\theta\sim F}[\theta Q_n(\theta)] \ge \bar\theta - \epsilon$, where $Q_n$ is built from any threshold $\hat\theta_n \in \Theta$ with $E_{\theta\sim F}[Q_n(\theta)] = 1/n$.
--
--   Differences from the source:
--   - reading: Lemma 9 stated without hypotheses → k = 1 and Assumption 1 as hypotheses; reason: the lemma is part of the proof of Theorem 3 (Appendix C), which assumes k = 1 and Assumption 1 ('throughout this section', p. 13)
--   - reading: Q_n with θ̂_n chosen so that E[Q_n] = 1/n → every θ̂_n ∈ Θ with E[Q_n] = 1/n; reason: the paper picks such a θ̂_n without naming one; the bound is stated for each
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 9, p. 34

import Mathlib
import Definitions.hex_23.hex_04.Def_StratMisrep_Qn
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

namespace StratMisrep

open MeasureTheory

/-- **Lemma 9** (arXiv:2603.04173v1, Lemma 9, p. 34). Let `k = 1` and assume Assumption 1 (the
setting of Appendix C). For every `ϵ > 0` there is `N₁` such that for every `n ≥ N₁`,
`n · E_{θ∼F}[θ · Q_n(θ)] ≥ θ̄ − ϵ`, where `Q_n` is built from any `θ̂_n ∈ Θ` with
`E_{θ∼F}[Q_n(θ)] = 1/n`. -/
theorem lemma_9 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) :
    ∀ ε > 0, ∃ N1 : ℕ, ∀ n ≥ N1, ∀ θhat ∈ Set.Icc D.lo D.hi,
      ∫ θ, Qn D η n θhat θ ∂D.law = 1 / (n : ℝ) →
        D.hi - ε ≤ (n : ℝ) * ∫ θ, θ * Qn D η n θhat θ ∂D.law := by sorry

end StratMisrep
