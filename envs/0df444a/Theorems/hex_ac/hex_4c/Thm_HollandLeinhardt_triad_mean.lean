-- Prove2me | Theorems.hex_ac.hex_4c.Thm_HollandLeinhardt_triad_mean
-- name    : HollandLeinhardt.triad_mean
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:32:29.919092+00:00
-- url     : https://prove2.me/theorems/ac4c5de8-1d01-589b-9e9d-adcb2a2ced5f
-- title:
--   The mean of a triad count
-- statement:
--   Let $X$ be a random digraph on $g$ nodes (arc indicators $X(\omega)_{ij}$, each measurable) under a probability measure $\mu$, and classify each induced subgraph on a set $K$ of nodes by its isomorphism class (`subgraphClass`). Write $H_u$ for the number of subgraphs of the given size in class $u$, $\bar p(u)$ for the average probability of class $u$, and $\bar p_j(u,v)$ for the average joint probability over pairs of node sets sharing $j$ nodes, as in Wasserman–Faust (14.16). For every triad type $u$ (an isomorphism class on 3 nodes),
--   $$\mathbb E(H_u) = \binom g3 \bar p(u).$$
--
--   _Role:_ the triad census, Holland and Leinhardt (1975); Wasserman and Faust, *Social Network Analysis* (1994), §14.3, §14.3.2.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Census.lean#L138-L141

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

theorem HollandLeinhardt.triad_mean (u : IsoClass 3) :
    μ[H 3 (subgraphClass 3 X) u] = g.choose 3 * pbar μ 3 (subgraphClass 3 X) u := by sorry
