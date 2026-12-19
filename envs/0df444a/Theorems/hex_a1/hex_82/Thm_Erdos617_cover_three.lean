-- Prove2me | Theorems.hex_a1.hex_82.Thm_Erdos617_cover_three
-- name    : Erdos617.cover_three
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:25.354547+00:00
-- url     : https://prove2.me/theorems/a182b90a-f880-5961-9ecc-b77e36b7cd60
-- title:
--   Three independent vertices dominate
-- statement:
--   If $\alpha(W) \le 3$ and $a, b, c \in W \setminus U$ are pairwise non-adjacent, then $|U| \le \mathrm{dg}(a,U)+\mathrm{dg}(b,U)+\mathrm{dg}(c,U)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L369-L412

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.cover_three {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3) :
    U.card ≤ dg G a U + dg G b U + dg G c U := by sorry
