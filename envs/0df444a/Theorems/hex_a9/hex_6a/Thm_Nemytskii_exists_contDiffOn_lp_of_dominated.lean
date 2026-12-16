-- Prove2me | Theorems.hex_a9.hex_6a.Thm_Nemytskii_exists_contDiffOn_lp_of_dominated
-- name    : Nemytskii.exists_contDiffOn_lp_of_dominated
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:30:49.707407+00:00
-- url     : https://prove2.me/theorems/a96a2f75-8618-513e-bb9d-61cbd4a04ddb
-- title:
--   $L^q$-dominated $C^2$ families are $C^1$ maps into $L^q$
-- statement:
--   Let $(\alpha,\mu)$ be a measure space, $1\le q\le\infty$, $\Lambda$ and $F$ real normed spaces, $p_0\in\Lambda$, $r\in\mathbb{R}$ and $f:\Lambda\times\alpha\to F$. Suppose there is $g\in L^q(\mu)$, real-valued, such that:
--   - for every $p\in B(p_0,r)$, $f(p,\cdot)$ is $\mu$-a.e. strongly measurable;
--   - for $\mu$-a.e. $z$, $p\mapsto f(p,z)$ is $C^2$ on $B(p_0,r)$ and
--   $$\bigl\|D^k_p f(p,z)\bigr\|\le g(z)\qquad\text{for all }p\in B(p_0,r),\ k=0,1,2.$$
--
--   Then $f(p,\cdot)\in L^q(\mu;F)$ for every $p\in B(p_0,r)$, and there is $T:\Lambda\to L^q(\mu;F)$ of class $C^1$ on $B(p_0,r)$ with $T(p)=f(p,\cdot)$ $\mu$-a.e. for every $p\in B(p_0,r)$.
--
--   Role: differentiating parameter-dependent functions as maps into $L^q$, with parameters in an arbitrary (possibly infinite-dimensional) normed space and a possibly infinite measure; e.g. the background terms of nonlinear elliptic operators between weighted Sobolev spaces.
--
--   **Formalization Note** `α : Type` with `[MeasurableSpace α]`, `μ : Measure α`, `q : ℝ≥0∞` with `[Fact (1 ≤ q)]`, `f : Λ → α → F` (all types in `Type`). The derivatives are `iteratedFDeriv ℝ k (fun p => f p z) p`, the a.e. statements are `∀ᵐ z ∂μ, …` with the quantifiers over `p` inside, and $T$ is `T : Λ → Lp F q μ` with `ContDiffOn ℝ 1 T (ball p₀ r)` and `T p =ᵐ[μ] f p`.
-- source:
--   Standard (differentiation of parameter-dependent integrands under domination; cf. Appell–Zabrejko, Nonlinear Superposition Operators, Cambridge 1990, Ch. 3)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Dominated `C²` families are `C¹` into `Lq`.** Let `f : Λ → α → F` (normed `Λ`, `F`) be such
that each `f p`, `p ∈ B(p₀, r)`, is a.e. strongly measurable, and for a.e. `z` the map
`p ↦ f p z` is `C²` on `B(p₀, r)` with its value and first two derivatives bounded there by
`g z`, where `g ∈ Lq(μ)`, `1 ≤ q`. Then every `f p`, `p ∈ B(p₀, r)`, lies in `Lq(μ)`, and some
`T : Λ → Lq(μ; F)` is `C¹` on `B(p₀, r)` with `T p = f p` a.e. for `p ∈ B(p₀, r)`. -/
theorem exists_contDiffOn_lp_of_dominated {α : Type} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Λ F : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Λ → α → F) (p₀ : Λ) (r : ℝ) (g : α → ℝ)
    (hg : MemLp g q μ) (hmeas : ∀ p ∈ ball p₀ r, AEStronglyMeasurable (f p) μ)
    (hsmooth : ∀ᵐ z ∂μ, ContDiffOn ℝ 2 (fun p => f p z) (ball p₀ r))
    (hbd : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun p => f p z) p‖ ≤ g z) :
    (∀ p ∈ ball p₀ r, MemLp (f p) q μ) ∧
      ∃ T : Λ → Lp F q μ, ContDiffOn ℝ 1 T (ball p₀ r) ∧ ∀ p ∈ ball p₀ r, T p =ᵐ[μ] f p := by
  sorry

end Nemytskii
