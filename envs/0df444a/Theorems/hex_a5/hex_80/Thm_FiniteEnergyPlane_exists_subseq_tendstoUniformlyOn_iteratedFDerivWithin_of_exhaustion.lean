-- Prove2me | Theorems.hex_a5.hex_80.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
-- name    : FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T18:31:46.835285+00:00
-- url     : https://prove2.me/theorems/a58096dc-53c2-51b5-ad14-1af7ad83e679
-- title:
--   Compactness in all derivatives on a convex set for maps defined on an exhaustion by bounded pieces
-- statement:
--   Let $s$ be a convex set with nonempty interior in a finite-dimensional real normed space $X$, and let $Y$ be a finite-dimensional real normed space. Let $R_\nu\to\infty$, and for each $\nu$ let $f_\nu:X\to Y$ be $C^\infty$ on $s_\nu=\{x\in s:\ \|x\|<R_\nu\}$. Suppose that for every compact $K\subseteq s$ and every $m\ge0$ there is $M$ such that
--   $$\|D^m_s f_\nu(x)\|\le M\qquad (x\in K)$$
--   for all sufficiently large $\nu$, where $D^m_s$ is the $m$-th derivative within $s$. Then there are a subsequence $(f_{\nu_j})$ and a map $v:X\to Y$, $C^\infty$ on $s$, such that for every $m\ge0$, $D^m_s f_{\nu_j}\to D^m_s v$ uniformly on every compact subset of $s$.
--
--   Role: $C^\infty_{\mathrm{loc}}$ compactness on a convex set (for instance a closed half-plane) for maps that are only defined on an exhausting family of bounded pieces of it.
--
--   **Formalization Note** The pieces are `{x | x ∈ s ∧ ‖x‖ < R ν}`; derivatives are `iteratedFDerivWithin ℝ m · s`, and the bound is required only `∀ᶠ ν in atTop`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `s` be a convex set with nonempty interior in a finite-dimensional real normed space `X`, and `Y` a
finite-dimensional real normed space. Let `R ν → ∞`, and let maps `f ν : X → Y` be `C^∞` on the part
`{x ∈ s, ‖x‖ < R ν}` of `s`. If on every compact `K ⊆ s` each derivative within `s` is bounded, uniformly
in all sufficiently large `ν`, then a subsequence converges to a map `v` that is `C^∞` on `s`, with every
derivative within `s` converging uniformly on every compact subset of `s`. -/
theorem exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) {x | x ∈ s ∧ ‖x‖ < R ν})
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  sorry

end FiniteEnergyPlane
