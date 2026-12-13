-- Prove2me | Theorems.hex_98.hex_96.Thm_HollandLeinhardt_triad_variance
-- name    : HollandLeinhardt.triad_variance
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:32:43.498672+00:00
-- url     : https://prove2.me/theorems/989619f2-d956-5863-9ef4-b2ab0563a095
-- title:
--   The variance of a triad count
-- statement:
--   Let $X$ be a random digraph on $g$ nodes (arc indicators $X(\omega)_{ij}$, each measurable) under a probability measure $\mu$, and classify each induced subgraph on a set $K$ of nodes by its isomorphism class (`subgraphClass`). Write $H_u$ for the number of subgraphs of the given size in class $u$, $\bar p(u)$ for the average probability of class $u$, and $\bar p_j(u,v)$ for the average joint probability over pairs of node sets sharing $j$ nodes, as in Wasserman–Faust (14.16). For every triad type $u$,
--   $$\operatorname{Var}(H_u) = \binom g3\Big\{\bar p(u)\big(1 - \bar p(u)\big) + \binom{g-3}{3}\big[\bar p_0(u,u) - \bar p(u)^2\big] + 3\binom{g-3}{2}\big[\bar p_1(u,u) - \bar p(u)^2\big] + 3(g-3)\big[\bar p_2(u,u) - \bar p(u)^2\big]\Big\}.$$
--
--   _Role:_ formula (14.17) for $k = 3$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L143-L160

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.triad_variance (u : IsoClass 3) :
    Var[H 3 (subgraphClass 3 X) u; μ] = g.choose 3 *
      (pbar μ 3 (subgraphClass 3 X) u * (1 - pbar μ 3 (subgraphClass 3 X) u) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2)) := by sorry
