-- Prove2me | Theorems.hex_b2.hex_e7.Thm_Erdos617_cover_two
-- name    : Erdos617.cover_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:12.275485+00:00
-- url     : https://prove2.me/theorems/b2e771d5-1c2d-5d9f-946e-b012c01f97c9
-- title:
--   Two non-adjacent vertices nearly dominate
-- statement:
--   In a set with independence number at most 3 and no $K_6$, two non-adjacent vertices $a, a'$ outside $U \subseteq W$ satisfy $|U| \le \mathrm{dg}(a,U) + \mathrm{dg}(a',U) + 5$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L311-L367

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.cover_two {W U : Finset V} {a a' : V} (hUW : U ⊆ W) (ha : a ∈ W) (ha' : a' ∈ W)
    (haU : a ∉ U) (ha'U : a' ∉ U) (hne : a ≠ a') (hnadj : ¬ G.Adj a a')
    (hα : AlphaLe G W 3) (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G a' U + 5 := by sorry
