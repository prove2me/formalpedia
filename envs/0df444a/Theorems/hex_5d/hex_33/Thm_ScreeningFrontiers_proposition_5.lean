-- Prove2me | Theorems.hex_5d.hex_33.Thm_ScreeningFrontiers_proposition_5
-- name    : ScreeningFrontiers.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:56.382136+00:00
-- url     : https://prove2.me/theorems/5d339f00-8640-5244-8acb-6c98ed5b74db
-- title:
--   Proposition 5 (Robust Nesting) — nested menus as surplus-elasticity and strong frontiers
-- statement:
--   Bundles $b\subseteq G$, $v$ monotone in $b$ with the main model's standing assumptions and $v(b,t)>0$ for $b\ne\emptyset$. For a nested menu $B$ with (i) and (ii), $B\cup\{\emptyset\}$ is an optimal menu for every admissible $F$ and redistributive $\lambda$; if moreover (i′) holds (consecutive increments positive with strictly increasing log-derivatives), it is optimal among stochastic mechanisms for every $F$ and $\lambda$.
--
--   Differences from the source:
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: bundles b ∈ 2^G with set inclusion → indicators Fin n → Bool with the pointwise order, ∅ = ⊥; reason: same objects
--   - reading: log-derivatives of v(b,·) in (i), (ii) → v(b,t) > 0 for b ≠ ∅; reason: standing assumption for elasticity comparisons (p. 12)
--   - reading: (ii) for any b₁ ∉ B → for any b₁ ∉ B with b₁ ≠ ∅; reason: ∅ belongs to every menu (footnote 11) and has no log-derivative
--   - reading: (i′) d/dt log(v(bᵢ,t) − v(b_{i−1},t)) < d/dt log(v(b_{i+1},t) − v(bᵢ,t)) for consecutive bᵢ → for b₁ < b₂ < b₃ in B ∪ {∅} with no element of B strictly between consecutive ones: positive increments and the log-derivative inequality; reason: the logarithms presuppose positive increments
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 5, p. 29

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_31.hex_a6.Def_ScreeningFrontiers_Bundling

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 5 (Robust Nesting)** (arXiv:2602.20087v2, Proposition 5, p. 29). For any nested
menu `B`, if (i) for any nonempty `b₁, b₂ ∈ B` with `b₁ ⊂ b₂`,
`d/dt log v(b₁,t) < d/dt log v(b₂,t)` for all `t`; and (ii) for any `b₁ ∉ B` there exists
`b₂ ∈ B` with `b₁ ⊂ b₂` and `d/dt log v(b₁,t) ≥ d/dt log v(b₂,t)` for all `t`; then the menu `B`
is optimal for all `F` and redistributive `λ`. If in addition (i′) writing
`B ∪ {∅} = {∅ = b₀ ⊂ b₁ ⊂ ⋯ ⊂ b_m}`, for `i = 1, …, m − 1`,
`d/dt log(v(bᵢ,t) − v(b_{i−1},t)) < d/dt log(v(b_{i+1},t) − v(bᵢ,t))` for all `t`, then the menu
`B` is optimal among stochastic mechanisms for all `F` and redistributive `λ`.

Bundles are `b : Fin n → Bool` (inclusion is `≤`, `∅ = ⊥`); `v` satisfies the main model's
standing assumptions, is monotone in the bundle and positive on nonempty bundles (p. 12, needed
for the logarithms). In (ii) the bundle `b₁ = ∅` is excluded (every menu contains `∅`). In (i′)
the consecutive increments are positive, as the logarithm presupposes. -/
theorem proposition_5 {n : ℕ} (tl th : ℝ) (v vt : Bundle n → ℝ → ℝ)
    (hM : IsScreeningModel tl th ⊥ v vt)
    (hmono : ∀ b b' : Bundle n, b ≤ b' → ∀ t ∈ Icc tl th, v b t ≤ v b' t)
    (hpos : ∀ b : Bundle n, b ≠ ⊥ → ∀ t ∈ Icc tl th, 0 < v b t)
    (B : Set (Bundle n)) (hnest : IsChain (· ≤ ·) B)
    (hi : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ ⊥ → b₁ < b₂ → ∀ t ∈ Icc tl th,
      vt b₁ t / v b₁ t < vt b₂ t / v b₂ t)
    (hii : ∀ b₁, b₁ ∉ B → b₁ ≠ ⊥ → ∃ b₂ ∈ B, b₁ < b₂ ∧ ∀ t ∈ Icc tl th,
      vt b₂ t / v b₂ t ≤ vt b₁ t / v b₁ t) :
    (∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
      IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
        OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) lam (insert ⊥ B)) ∧
    ((∀ b₁ ∈ insert ⊥ B, ∀ b₂ ∈ insert ⊥ B, ∀ b₃ ∈ insert ⊥ B, b₁ < b₂ → b₂ < b₃ →
        (∀ c ∈ B, ¬ (b₁ < c ∧ c < b₂)) → (∀ c ∈ B, ¬ (b₂ < c ∧ c < b₃)) →
        ∀ t ∈ Icc tl th, 0 < v b₂ t - v b₁ t ∧ 0 < v b₃ t - v b₂ t ∧
          incLogDeriv v vt b₁ b₂ t < incLogDeriv v vt b₂ b₃ t) →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
        IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
          OptimalAmongStochastic v (Icc tl th) univ (densityMeasure tl th f) lam (insert ⊥ B)) := by sorry

end ScreeningFrontiers
