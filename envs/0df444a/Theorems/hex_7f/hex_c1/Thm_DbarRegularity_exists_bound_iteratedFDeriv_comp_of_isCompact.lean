-- Prove2me | Theorems.hex_7f.hex_c1.Thm_DbarRegularity_exists_bound_iteratedFDeriv_comp_of_isCompact
-- name    : DbarRegularity.exists_bound_iteratedFDeriv_comp_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T10:09:21.163876+00:00
-- url     : https://prove2.me/theorems/7fc1760e-1f86-5c5c-bb4b-9e639233d1c2
-- title:
--   Uniform derivative bounds for compositions with inner maps valued in a compact set
-- statement:
--   Let $\Lambda,T,E,F$ be real normed spaces, $n\in\mathbb N$, $K\subseteq T$ compact, $p_0\in\Lambda$, $e_0\in E$ and $G:\Lambda\times T\times E\to F$ a map that is of class $C^n$ on a neighbourhood of $(p_0,t,e_0)$ for every $t\in K$. Let $C\in\mathbb R$. Then there are $\delta>0$ and $M$ with the following property. Let $j:\Lambda\times E\to T$ be any map and $x\in\Lambda\times E$ with $\|x-(p_0,e_0)\|<\delta$ (max norm) such that $j$ is of class $C^n$ on a neighbourhood of $x$, $j(x)\in K$, and $\|D^ij(x)\|\le C$ for $1\le i\le n$. Then for every $m\le n$ the $m$-th derivative at $x$ of
--   $$w=(w_1,w_2)\mapsto G\bigl(w_1,\;j(w),\;w_2\bigr)$$
--   has norm at most $M$.
--
--   Role: derivative bounds for a fixed nonlinearity composed with a whole family of inner maps, with constants independent of the inner map; only $K$ is assumed compact ($\Lambda$ and $E$ may be infinite-dimensional). Used for bounds uniform over families of charts, e.g. in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: "$C^n$ on a neighbourhood" is `ContDiffAt ℝ n` with `n : ℕ`, derivatives are `iteratedFDeriv ℝ`, the inner map enters as `fun w : Λ × E => G (w.1, j w, w.2)`, and the condition on $x$ is `x ∈ ball (p₀, e₀) δ`. $\delta$ and $M$ do not depend on $j$ or $x$.
-- source:
--   Standard (multivariable calculus and compactness)

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

open Metric Set

/-- Uniform derivative bounds for `w ↦ G (w.1, j w, w.2)` over all inner maps `j` with values in a
compact set and bounded derivatives. Let `G : Λ × T × E → F` be `Cⁿ` near every point `(p₀, t, e₀)`
with `t ∈ K`, `K ⊆ T` compact, and `C ∈ ℝ`. Then there are `δ > 0` and `M` such that for every map
`j : Λ × E → T` and every `x` within `δ` of `(p₀, e₀)` at which `j` is `Cⁿ`, `j x ∈ K` and the
derivatives of `j` of orders `1, …, n` are bounded by `C`, the derivatives of order `≤ n` of
`w ↦ G (w.1, j w, w.2)` at `x` are bounded by `M`. -/
theorem exists_bound_iteratedFDeriv_comp_of_isCompact {Λ T E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Λ × T × E → F) (n : ℕ)
    (K : Set T) (hK : IsCompact K) (p₀ : Λ) (e₀ : E)
    (hG : ∀ t ∈ K, ContDiffAt ℝ n G (p₀, t, e₀)) (C : ℝ) :
    ∃ δ > 0, ∃ M : ℝ, ∀ j : Λ × E → T, ∀ x ∈ ball (p₀, e₀) δ, ContDiffAt ℝ n j x → j x ∈ K →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i j x‖ ≤ C) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun w : Λ × E => G (w.1, j w, w.2)) x‖ ≤ M := by
  sorry

end DbarRegularity
