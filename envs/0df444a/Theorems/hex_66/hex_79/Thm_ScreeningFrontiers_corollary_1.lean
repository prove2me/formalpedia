-- Prove2me | Theorems.hex_66.hex_79.Thm_ScreeningFrontiers_corollary_1
-- name    : ScreeningFrontiers.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:53.46819+00:00
-- url     : https://prove2.me/theorems/66797733-b01d-5811-b183-45799260e585
-- title:
--   Corollary 1 — coordinate-ordered finite menus: a surplus-elasticity frontier exists and is optimal
-- statement:
--   Let $X$ be finite, its allocations other than $\emptyset$ labelled injectively by $(a,b)\in\mathbb R^2$, with $(a,b)\preceq_{surplus}(a',b')$ if $a\le a'$ (strictly if $a<a'$) and $(a,b)\preceq_{elasticity}(a',b')$ if $b\le b'$ (strictly if $b<b'$). Then some $X^\star\subseteq X$ is a surplus-elasticity frontier, and $X^\star\cup\{\emptyset\}$ is an optimal menu for every admissible type distribution and redistributive welfare weight.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: surplus and elasticity orders defined on demand curves P(x,q) = v(x,F⁻¹(1−q)), strict for q ∈ (0,1) → type-space forms (1), (2) of p. 12 on [t̲,t̄], strict on (t̲,t̄), with d/dt log v = v_t / v; reason: equivalent because F is a strictly increasing bijection [t̲,t̄] → [0,1] (p. 12, footnote 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: X = {(aᵢ,bᵢ)} ⊂ ℝ² → a finite (discrete) type of allocations with an injective labelling ℓ : X → ℝ² off ∅; reason: same objects
--   - reading: elasticity comparisons → v(x,t) > 0 for x ≠ ∅; reason: standing assumption for elasticity comparisons (p. 12)
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Corollary 1, p. 15

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Corollary 1** (arXiv:2602.20087v2, Corollary 1, p. 15). Consider any finite
`X = {(aᵢ,bᵢ)}ᵢ₌₁ⁿ ⊂ ℝ²`. Suppose `(a,b) ⪯surplus (a',b')` if `a ≤ a'` and strictly so if `a < a'`;
`(a,b) ⪯elasticity (a',b')` if `b ≤ b'` and strictly so if `b < b'`. Then the surplus-elasticity
frontier exists and is optimal.

The allocations other than the outside option `o` are labelled injectively by points
`ℓ x = (a,b) ∈ ℝ²`; the hypotheses are one-directional implications about the orders induced by
`v`. "Optimal" is robust optimality: for every admissible type distribution and redistributive
welfare weight. -/
theorem corollary_1 {X : Type*} [TopologicalSpace X] [DiscreteTopology X] [Finite X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (hpos : ∀ x, x ≠ o → ∀ t ∈ Icc tl th, 0 < v x t)
    (ℓ : X → ℝ × ℝ) (hℓ : ∀ x y, x ≠ o → y ≠ o → ℓ x = ℓ y → x = y)
    (hS : ∀ x y, x ≠ o → y ≠ o → (ℓ x).1 ≤ (ℓ y).1 → surplusLE v tl th x y)
    (hS' : ∀ x y, x ≠ o → y ≠ o → (ℓ x).1 < (ℓ y).1 → surplusLT v tl th x y)
    (hE : ∀ x y, x ≠ o → y ≠ o → (ℓ x).2 ≤ (ℓ y).2 → elasLE v vt o tl th x y)
    (hE' : ∀ x y, x ≠ o → y ≠ o → (ℓ x).2 < (ℓ y).2 → elasLT v vt o tl th x y) :
    ∃ Xs : Set X, IsSEFrontier v vt o tl th Xs ∧
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
        IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
          OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs) := by sorry

end ScreeningFrontiers
