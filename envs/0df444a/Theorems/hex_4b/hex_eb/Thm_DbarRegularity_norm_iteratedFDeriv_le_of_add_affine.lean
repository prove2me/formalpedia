-- Prove2me | Theorems.hex_4b.hex_eb.Thm_DbarRegularity_norm_iteratedFDeriv_le_of_add_affine
-- name    : DbarRegularity.norm_iteratedFDeriv_le_of_add_affine
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:26:20.55124+00:00
-- url     : https://prove2.me/theorems/4bebe305-cd86-520a-8dbb-95896532f6f9
-- title:
--   Linear growth of the derivatives of a map that is affine along a direction
-- statement:
--   Let $E,Y,G$ be real normed spaces, $\iota:Y\to E$ a continuous linear map and $S\subseteq E$ open with $x+\iota v\in S$ for all $x\in S$, $v\in Y$. Let $f:E\to G$ be $C^n$ on $S$ ($n\in\mathbb N$) and affine along $\iota$ on $S$:
--   $$f(x+\iota(v+v'))=f(x+\iota v)+f(x+\iota v')-f(x)\qquad(x\in S,\ v,v'\in Y).$$
--   Let $S_0\subseteq S$, $\delta>0$ and $M$ be such that $\|D^mf(x+\iota v)\|\le M$ for all $x\in S_0$, $\|v\|<\delta$ and $m\le n$. Then for all $x\in S_0$, all $v\in Y$ and $m\le n$,
--   $$\|D^mf(x+\iota v)\|\le\Bigl(3M+\frac{4M}{\delta}\Bigr)(1+\|v\|).$$
--
--   Role: turns bounds of the derivatives of a map that is affine in one group of variables (e.g. a nonlinear differential operator that is affine in its highest-order jet) on a small neighbourhood into bounds of linear growth in those variables.
--
--   **Formalization Note**: $D^mf$ is the global `iteratedFDeriv ℝ m f`, "$C^n$ on $S$" is `ContDiffOn ℝ n f S` with `n : ℕ`, and $\iota$ is `ι : Y →L[ℝ] E`.
-- source:
--   Standard multivariable calculus (derivatives of maps affine in some variables)

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

open Metric Set

/-- Linear growth of the derivatives of a map that is affine along a direction. Let `f` be `Cⁿ` on an
open set `S` that is invariant under translation by the range of `ι : Y →L[ℝ] E`, and let `f` be
affine along `ι` at every point of `S`. If the derivatives of order `≤ n` of `f` are bounded by `M` at
the points `x + ι v` with `x ∈ S₀ ⊆ S` and `‖v‖ < δ`, then at `x + ι v` for every `v` they are bounded
by `(3 M + 4 M / δ) (1 + ‖v‖)`. -/
theorem norm_iteratedFDeriv_le_of_add_affine {E Y G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (S : Set E) (hS : IsOpen S) (n : ℕ) (f : E → G) (hf : ContDiffOn ℝ n f S)
    (ι : Y →L[ℝ] E) (hSι : ∀ x ∈ S, ∀ v : Y, x + ι v ∈ S)
    (haff : ∀ x ∈ S, ∀ v v' : Y, f (x + ι (v + v')) = f (x + ι v) + f (x + ι v') - f x)
    (S₀ : Set E) (hS₀ : S₀ ⊆ S) (δ M : ℝ) (hδ : 0 < δ)
    (hM : ∀ x ∈ S₀, ∀ v : Y, ‖v‖ < δ → ∀ m ≤ n, ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ M) :
    ∀ x ∈ S₀, ∀ v : Y, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ (3 * M + 4 * M / δ) * (1 + ‖v‖) := by
  sorry

end DbarRegularity
