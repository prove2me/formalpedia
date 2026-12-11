-- Prove2me | Theorems.hex_d2.hex_d7.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
-- name    : FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:24:31.512018+00:00
-- url     : https://prove2.me/theorems/d2d7cb0e-d94f-53a0-9a58-19e4909aba3d
-- title:
--   C-infinity compactness on a relatively open part of a convex set, up to its boundary
-- statement:
--   Let $s$ be a convex set with nonempty interior in a finite-dimensional real normed space $X$, let $U\subseteq X$ be open, and let $Y$ be a finite-dimensional real normed space. Let $f_\nu:X\to Y$ be $C^\infty$ on $s\cap U$. Assume that for every compact $K\subseteq s\cap U$ and every $m\ge 0$ there is $M$ such that $\|D^m_s f_\nu(x)\|\le M$ for all $x\in K$ and all sufficiently large $\nu$, where $D^m_s$ is the $m$-th derivative within $s$.
--
--   Then there are a subsequence $f_{\varphi(\nu)}$ and a map $v:X\to Y$, $C^\infty$ on $s\cap U$, such that for every compact $K\subseteq s\cap U$ and every $m$, $D^m_s f_{\varphi(\nu)}\to D^m_s v$ uniformly on $K$.
--
--   Role: a $C^\infty_{loc}$ compactness statement up to the boundary of a convex domain, on a part of it cut out by an open set (for instance a closed disk minus a boundary point), where the bounds are only available away from the rest of the domain.
--
--   **Formalization Note** $D^m_s f$ is `iteratedFDerivWithin ℝ m f s`; the bounds are `∀ K ⊆ s ∩ U, IsCompact K → ∀ m, ∃ M, ∀ᶠ ν in atTop, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M`. Nothing is assumed about $f_\nu$ outside $s\cap U$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- `C^∞_loc` compactness on a relatively open part of a convex set, up to its boundary. Let `s` be a convex set
with nonempty interior in a finite-dimensional real normed space `X`, `U ⊆ X` open, and `Y` a finite-dimensional
real normed space. Let maps `f ν : X → Y` be `C^∞` on `s ∩ U`. If on every compact `K ⊆ s ∩ U` each derivative
within `s` is bounded, uniformly in all sufficiently large `ν`, then a subsequence converges to a map `v` that is
`C^∞` on `s ∩ U`, with every derivative within `s` converging uniformly on every compact subset of `s ∩ U`. -/
theorem exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (U : Set X) (hU : IsOpen U)
    (f : ℕ → X → Y) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) (s ∩ U))
    (hb : ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v (s ∩ U) ∧
      ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  sorry

end FiniteEnergyPlane
