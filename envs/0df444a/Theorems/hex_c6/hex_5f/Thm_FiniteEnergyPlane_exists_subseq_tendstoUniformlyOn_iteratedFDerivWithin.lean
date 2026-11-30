-- Prove2me | Theorems.hex_c6.hex_5f.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
-- name    : FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T08:41:30.113728+00:00
-- url     : https://prove2.me/theorems/c65f95e3-8f40-57de-8ebc-7a69c7af72a1
-- title:
--   Smooth maps on a convex set with locally uniformly bounded derivatives have a subsequence converging with all derivatives
-- statement:
--   Let $X$ and $Y$ be finite-dimensional real normed spaces and $s\subseteq X$ convex with nonempty interior. Let $f_\nu:X\to Y$ be $C^\infty$ on $s$, and suppose that for every compact $K\subseteq s$ and every $m\in\mathbb{N}$ the $m$-th derivatives of the $f_\nu$ within $s$ are bounded on $K$ uniformly in $\nu$. Then there are a subsequence $f_{\varphi(\nu)}$ and a map $v:X\to Y$, $C^\infty$ on $s$, such that for every compact $K\subseteq s$ and every $m\in\mathbb{N}$ (including $m=0$) the $m$-th derivatives of $f_{\varphi(\nu)}$ within $s$ converge uniformly on $K$ to the $m$-th derivative of $v$ within $s$.
--
--   Role: $C^\infty$ compactness on domains with boundary, such as closed disks or half-disks, where compact sets may touch the boundary.
--
--   **Formalization Note** Derivatives within $s$ are `iteratedFDerivWithin ℝ m (f ν) s`; uniform convergence is `TendstoUniformlyOn` along `atTop`.
-- source:
--   Standard real analysis (compactness of families of smooth maps)

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `s` be a convex set with nonempty interior in a finite-dimensional real normed space `X`, and `Y` a
finite-dimensional real normed space. If maps `f ν : X → Y` are `C^∞` on `s` and, on every compact `K ⊆ s`,
each derivative within `s` is bounded uniformly in `ν`, then a subsequence converges to a map `v` that is
`C^∞` on `s`, with every derivative within `s` converging uniformly on every compact subset of `s`. -/
theorem exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) s)
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  sorry

end FiniteEnergyPlane
