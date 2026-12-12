-- Prove2me | Theorems.hex_5f.hex_94.Thm_ExPostPrivacy_whitehouse_laplace_grid
-- name    : ExPostPrivacy.whitehouse_laplace_grid
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:59:17.875529+00:00
-- url     : https://prove2.me/theorems/5f941db7-82fb-5d30-8d4e-553d84cc7811
-- title:
--   From Whitehouse jumps to Rogers Laplace grids
-- statement:
--   With independent reverse differences and Laplace marginals, each shifted grid prefix through $n$ has the same law as the marked construction restricted to $[t_n,t_0]$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix D, specialization to Rogers Lemma A.1

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_laplace_grid {d : ℕ} (g : Schedule) (ν : Measure (Trace d))
    (hν : LaplaceMarginals g ν) (n : ℕ) (a : Vec d) :
    let η := g.t n
    let U := g.t 0
    (shifted ν a).map (clip n) =
      (sequenceLaw (fixedClock g d) (jumpVector η U) (jumpProduct d η U) a).map (clip n) := by sorry

end ExPostPrivacy
