-- Prove2me | Theorems.hex_cf.hex_5e.Thm_ScreeningFrontiers_lemma_1
-- name    : ScreeningFrontiers.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:49.93949+00:00
-- url     : https://prove2.me/theorems/cf5ea439-b394-58b8-ab30-65537e6ca71d
-- title:
--   Lemma 1 (Reconstruction) — the reconstruction preserves downward IC
-- statement:
--   Let $X^\star=\{\emptyset,x_1,\dots,x_m\}$ be a finite surplus-elasticity frontier listed in increasing surplus order and $(x,p)$ a deterministic mechanism satisfying all downward IC constraints. Then its $(X^\star,x,p)$-reconstruction $(a,p)$ satisfies all downward IC constraints: $v(a(t),t)-p(t)\ge v(a(\hat t),t)-p(\hat t)$ for all $\hat t<t$ in $T$, where $v(a,t)=E_{x\sim a}v(x,t)$.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: surplus and elasticity orders defined on demand curves P(x,q) = v(x,F⁻¹(1−q)), strict for q ∈ (0,1) → type-space forms (1), (2) of p. 12 on [t̲,t̄], strict on (t̲,t̄), with d/dt log v = v_t / v; reason: equivalent because F is a strictly increasing bijection [t̲,t̄] → [0,1] (p. 12, footnote 13)
--   - encoding: x⁺(t), x⁻(t) as inf/sup in the surplus order on X⋆ → the least index i with v(x_i,t) ≥ v(x(t),t) and the greatest index with v(x_i,t) < v(x(t),t) in the surplus-ordered listing; reason: inf and sup in a finite chain
--   - generalization: (x,p) a measurable mechanism on a compact metric X → any maps x, p and any topological space X; reason: downward IC is a pointwise property; the source case is included
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 1, p. 24

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_5b.hex_0c.Def_ScreeningFrontiers_Reconstruction

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Lemma 1 (Reconstruction)** (arXiv:2602.20087v2, Lemma 1, p. 24). Let `X⋆ = {∅, x₁, …, x_m}`
be a surplus-elasticity frontier. Let `(x,p)` be any deterministic mechanism that satisfies all
downward IC constraints. Let `(a,p)` be the `(X⋆,x,p)`-reconstruction. Then `(a,p)` satisfies all
downward IC constraints: for all `t̂ < t ∈ T`, `v(a(t),t) − p(t) ≥ v(a(t̂),t) − p(t̂)`, where
`v(a,t) := E_{x∼a}[v(x,t)]`.

The frontier is listed as `xs 0 = o, xs 1, …, xs m` in increasing surplus order. -/
theorem lemma_1 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    {m : ℕ} (xs : Fin (m + 1) → X) (hxs0 : xs 0 = o)
    (hord : ∀ i j : Fin (m + 1), i < j → surplusLT v tl th (xs i) (xs j))
    (hF : IsSEFrontier v vt o tl th (range xs))
    (mech : Mech X) (hdic : DownwardIC v (Icc tl th) mech) :
    DownwardIC (lotteryValue v) (Icc tl th) (reconstruction v o xs mech) := by sorry

end ScreeningFrontiers
