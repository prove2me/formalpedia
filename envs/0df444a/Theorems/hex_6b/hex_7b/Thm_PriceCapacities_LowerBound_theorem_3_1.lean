-- Prove2me | Theorems.hex_6b.hex_7b.Thm_PriceCapacities_LowerBound_theorem_3_1
-- name    : PriceCapacities.LowerBound.theorem_3_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:36:59.952023+00:00
-- url     : https://prove2.me/theorems/6b7b0045-9913-5945-bfc8-592c84ab4cde
-- title:
--   Theorem 3.1 — weighted-subset lower bound for capacitated k-means
-- statement:
--   There is an absolute constant $c>0$ such that for every integer $k\geq1$ and $0<\varepsilon<1/4$ there is an unweighted finite Euclidean input $P$ on which every weighted-subset capacitated $k$-means $\varepsilon$-coreset $Q$ satisfies $$|\operatorname{supp}Q|\geq c\min\{k\varepsilon^{-4},k^2\varepsilon^{-2}\}.$$ Here $Q$ is supported on $P$, preserves total mass, and approximates every feasible capacitated assignment cost for up to $k$ centers. The construction establishes the weighted-subset obstruction before the arbitrary-location lower bound of Section 10.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Theorem 3.1, Section 3. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/CapacitatedCoresets/WarmupFull.lean#L101

import Definitions.hex_3b.hex_a3.Def_PriceCapacities_LowerBound_WeightedSubsetModel
open CapacitatedCoresets

namespace PriceCapacities.LowerBound

theorem theorem_3_1 :
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    SubsetCapacitatedHardInstance k ε (c * warmupRate k ε) := by sorry

end PriceCapacities.LowerBound
