-- Prove2me | Theorems.hex_82.hex_54.Thm_FiniteEnergyPlane_exists_tendstoUniformlyOn_of_norm_fderivWithin_le
-- name    : FiniteEnergyPlane.exists_tendstoUniformlyOn_of_norm_fderivWithin_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T08:54:08.229281+00:00
-- url     : https://prove2.me/theorems/8254491e-10b3-525c-a8e7-03ac8be30c10
-- title:
--   Uniform convergence up to the boundary of a convex set from bounded derivatives and convergence in the interior
-- statement:
--   Let $X$ be a real normed space, $W$ a real Banach space and $s\subseteq X$ convex with nonempty interior. Let $a_\nu:X\to W$ have a derivative $a'_\nu(x)$ within $s$ at every $x\in s$, and suppose that for every compact $K\subseteq s$ there is $M$ with $\|a'_\nu(x)\|\le M$ for all $\nu$ and $x\in K$. If $(a_\nu)$ is uniformly Cauchy on every compact subset of the interior of $s$, then there is $b:X\to W$ such that $a_\nu\to b$ uniformly on every compact subset of $s$.
--
--   Role: extends uniform convergence from the interior of a convex domain to compact sets that touch its boundary.
--
--   **Formalization Note** Derivatives within $s$ are `HasFDerivWithinAt`; uniform Cauchy and uniform convergence are `UniformCauchySeqOn` and `TendstoUniformlyOn` along `atTop`.
-- source:
--   Standard real analysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Let `s` be a convex set with nonempty interior in a real normed space `X`, and `W` a real Banach space.
Let `a ν : X → W` have derivatives `a' ν x` within `s` at every `x ∈ s`, bounded on every compact subset of `s`
uniformly in `ν`. If `(a ν)` is uniformly Cauchy on every compact subset of the interior of `s`, then it converges
uniformly on every compact subset of `s` to some `b : X → W`. -/
theorem exists_tendstoUniformlyOn_of_norm_fderivWithin_le {X W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {s : Set X}
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (a : ℕ → X → W) (a' : ℕ → X → X →L[ℝ] W)
    (ha : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (a ν) (a' ν x) s x)
    (hM : ∀ K ⊆ s, IsCompact K → ∃ M : ℝ, ∀ ν, ∀ x ∈ K, ‖a' ν x‖ ≤ M)
    (hint : ∀ K ⊆ interior s, IsCompact K → UniformCauchySeqOn a atTop K) :
    ∃ b : X → W, ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn a b atTop K := by
  sorry

end FiniteEnergyPlane
