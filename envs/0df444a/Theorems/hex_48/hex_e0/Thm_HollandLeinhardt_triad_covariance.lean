-- Prove2me | Theorems.hex_48.hex_e0.Thm_HollandLeinhardt_triad_covariance
-- name    : HollandLeinhardt.triad_covariance
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:32:54.536486+00:00
-- url     : https://prove2.me/theorems/48e08049-a22d-520c-8e30-40abb85f03e6
-- title:
--   The covariance of two triad counts
-- statement:
--   Let $X$ be a random digraph on $g$ nodes (arc indicators $X(\omega)_{ij}$, each measurable) under a probability measure $\mu$, and classify each induced subgraph on a set $K$ of nodes by its isomorphism class (`subgraphClass`). Write $H_u$ for the number of subgraphs of the given size in class $u$, $\bar p(u)$ for the average probability of class $u$, and $\bar p_j(u,v)$ for the average joint probability over pairs of node sets sharing $j$ nodes, as in Wasserman–Faust (14.16). For triad types $u \ne v$,
--   $$\operatorname{Cov}(H_u, H_v) = \binom g3\Big\{-\bar p(u)\bar p(v) + \binom{g-3}{3}\big[\bar p_0(u,v) - \bar p(u)\bar p(v)\big] + 3\binom{g-3}{2}\big[\bar p_1(u,v) - \bar p(u)\bar p(v)\big] + 3(g-3)\big[\bar p_2(u,v) - \bar p(u)\bar p(v)\big]\Big\}.$$
--
--   _Role:_ formula (14.18) for $k = 3$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L162-L178

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.triad_covariance {u v : IsoClass 3} (huv : u ≠ v) :
    cov[H 3 (subgraphClass 3 X) u, H 3 (subgraphClass 3 X) v; μ] = g.choose 3 *
      (-(pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v)) := by sorry
