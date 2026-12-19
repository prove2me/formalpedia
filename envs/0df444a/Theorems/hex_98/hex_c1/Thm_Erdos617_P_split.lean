-- Prove2me | Theorems.hex_98.hex_c1.Thm_Erdos617_P_split
-- name    : Erdos617.P_split
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:14.380978+00:00
-- url     : https://prove2.me/theorems/98c17fc6-96e5-59b2-a07c-f066d1868fd8
-- title:
--   Splitting the edges at a vertex
-- statement:
--   For $v \in W$, with $N$ the neighbours and $U$ the non-neighbours of $v$ in $W$: $P(W) = P(N) + P(U) + 2\,\mathrm{cr}(N,U) + 2\,\mathrm{dg}(v,W)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L134-L144

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P_split {v : V} {W : Finset V} (hv : v ∈ W) :
    P G W = P G (nb G v W) + P G (nn G v W) + 2 * cr G (nb G v W) (nn G v W)
      + 2 * dg G v W := by sorry
