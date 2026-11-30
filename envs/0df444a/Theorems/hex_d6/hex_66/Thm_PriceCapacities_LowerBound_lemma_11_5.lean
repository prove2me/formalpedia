-- Prove2me | Theorems.hex_d6.hex_66.Thm_PriceCapacities_LowerBound_lemma_11_5
-- name    : PriceCapacities.LowerBound.lemma_11_5
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T14:39:24.047276+00:00
-- url     : https://prove2.me/theorems/d666123a-588e-5131-bae8-58b1d466b910
-- title:
--   Lemma 11.5 — coarse precision and baseline lower bounds for unconstrained coresets
-- statement:
--   For every real exponent $z\ge1$, a constant $c_z>0$ works for every $k\ge2$ and $0<\varepsilon<1$. There are two finite unweighted Euclidean inputs with distinct sites. Every nonnegative weighted coreset at arbitrary locations for the first has at least $c_z k\min(k,\varepsilon^{-(z+2)})$ sites, and every such coreset for the second has at least $c_z k/\varepsilon^2$ sites. Queries use at most $k$ centers.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Section 11. https://github.com/sudarshanshy/capacitated-coresets-lean/blob/54b6ee5f3275d21e77246f3ab4ab7e2d0d207ae5/source/Capacitated_Coresets_28.pdf

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
open CapacitatedCoresets

namespace PriceCapacities.LowerBound

theorem lemma_11_5 : ∀ z : ℝ, 1 ≤ z → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      DistinctUnconstrainedHardInstance k z ε (c * ((k : ℝ) * min (k : ℝ) (ε ^ (-(z + 2))))) ∧
      DistinctUnconstrainedHardInstance k z ε (c * baselineRate k ε) := by sorry

end PriceCapacities.LowerBound
