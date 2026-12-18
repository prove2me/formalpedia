-- Prove2me | Theorems.hex_a8.hex_b2.Thm_ScreeningFrontiers_lemma_5
-- name    : ScreeningFrontiers.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:54.385598+00:00
-- url     : https://prove2.me/theorems/a8b2d9df-e617-5a9f-8aac-ac26e80ef1cc
-- title:
--   Lemma 5 (corrected: strict inequality at interior types) — log-derivative inequality on T′
-- statement:
--   Let $X^\star=\{\emptyset,x_1,\dots,x_m\}$ be a surplus-elasticity frontier listed in increasing surplus order, $x\notin X^\star$, and $x_k\ne\emptyset$ with $x\preceq_{elasticity}x_k$. For $1\le i<j\le k$ and $T'=\{s\in T: v(x_j,s)>v(x,s)>v(x_i,s)\}$: $\tfrac{d}{dt}\log(v(x,t)-v(x_i,t))\ge\tfrac{d}{dt}\log(v(x_j,t)-v(x_i,t))$ on $T'$, strictly at every $t\in T'$ with $\underline t<t<\overline t$; and $T'$ is an interval when nonempty.
--
--   Differences from the source:
--   - correction: the strict inequality d/dt log(v(x,t) − v(x_i,t)) > d/dt log(v(x_j,t) − v(x_i,t)) holds for all t ∈ T′ → ≥ on T′ and > on T′ ∩ (t̲,t̄); reason: the strict elasticity order is strict only for q ∈ (0,1) (p. 12), so at an endpoint type the inequality can be an equality: T = [0,1], v(x₁,t) = 1+t, v(x₂,t) = 3(1+t)e^{−(1−t)²}, v(x,t) = 2(1+t)e^{−(1−t)²}; X⋆ = {∅,x₁,x₂} is a surplus-elasticity frontier of {∅,x₁,x₂,x}, x ⪯elasticity x₂, t = 1 ∈ T′ and both log-derivatives equal 1/2 (DISPROOF.md); the proof's chain is strict exactly at interior types
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: surplus and elasticity orders defined on demand curves P(x,q) = v(x,F⁻¹(1−q)), strict for q ∈ (0,1) → type-space forms (1), (2) of p. 12 on [t̲,t̄], strict on (t̲,t̄), with d/dt log v = v_t / v; reason: equivalent because F is a strictly increasing bijection [t̲,t̄] → [0,1] (p. 12, footnote 13)
--   - generalization: X a compact metric space (main model) → any topological space X; reason: the statement concerns finitely many allocations; it specializes to the compact metric case
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 5, p. 46

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Lemma 5** (arXiv:2602.20087v2, Lemma 5, p. 46), with the strict inequality stated at interior
types. Let `X⋆ = {∅, x₁, …, x_m}` be a surplus-elasticity frontier, ordered by the surplus order.
For any `x ∉ X⋆`, let `x_k ∈ X⋆` be such that `x_k ≠ ∅` and `x ⪯elasticity x_k`. Then for all
`1 ≤ i < j ≤ k`, on `T' := {s ∈ T : v(x_j,s) > v(x,s) > v(x_i,s)}`,
`d/dt log(v(x,t) − v(x_i,t)) ≥ d/dt log(v(x_j,t) − v(x_i,t))`, with strict inequality at every
`t ∈ T'` with `t̲ < t < t̄`; and if `T' ≠ ∅` then `T'` is an interval.

The frontier is listed as `xs 0 = o, xs 1, …, xs m`, strictly increasing in the surplus order. -/
theorem lemma_5 {X : Type*} [TopologicalSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    {m : ℕ} (xs : Fin (m + 1) → X) (hxs0 : xs 0 = o)
    (hord : ∀ i j : Fin (m + 1), i < j → surplusLT v tl th (xs i) (xs j))
    (hF : IsSEFrontier v vt o tl th (range xs))
    (x : X) (hx : x ∉ range xs) (k : Fin (m + 1)) (hk : xs k ≠ o)
    (hel : elasLE v vt o tl th x (xs k))
    (i j : Fin (m + 1)) (hi : 1 ≤ (i : ℕ)) (hij : i < j) (hjk : j ≤ k) :
    let T' := {s ∈ Icc tl th | v x s < v (xs j) s ∧ v (xs i) s < v x s}
    (∀ t ∈ T', incLogDeriv v vt (xs i) (xs j) t ≤ incLogDeriv v vt (xs i) x t) ∧
      (∀ t ∈ T', t ∈ Ioo tl th → incLogDeriv v vt (xs i) (xs j) t < incLogDeriv v vt (xs i) x t) ∧
      (T'.Nonempty → T'.OrdConnected) := by sorry

end ScreeningFrontiers
