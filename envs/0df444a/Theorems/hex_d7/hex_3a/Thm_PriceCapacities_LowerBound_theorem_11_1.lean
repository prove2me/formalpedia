-- Prove2me | Theorems.hex_d7.hex_3a.Thm_PriceCapacities_LowerBound_theorem_11_1
-- name    : PriceCapacities.LowerBound.theorem_11_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T15:34:04.325479+00:00
-- url     : https://prove2.me/theorems/d73a9a6c-6643-53ba-ac31-0898be7a0c72
-- title:
--   Theorem 11.1 — support lower bound for unconstrained Euclidean clustering coresets
-- statement:
--   For every real exponent $z\ge1$, every $k\ge2$ and every $0<\varepsilon<1$, some finite set of distinct unweighted Euclidean points requires arbitrary-location, nonnegative-weight coresets of support size at least $c_z k\varepsilon^{-2}\min(\varepsilon^{-z},k^{z/(z+2)})/(1+\log(k/\varepsilon))^p$. The constants depend only on the exponent and every list of at most $k$ centers is tested.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Section 11. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/source/Capacitated_Coresets_28.pdf

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
open CapacitatedCoresets

namespace PriceCapacities.LowerBound

theorem theorem_11_1 : ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∃ p : ℕ,
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε
        (c * ((k : ℝ) * ε ^ (-2 : ℝ) * min (ε ^ (-z)) ((k : ℝ) ^ (z / (z + 2))))
          / (1 + Real.log ((k : ℝ) / ε)) ^ p) := by sorry

end PriceCapacities.LowerBound
