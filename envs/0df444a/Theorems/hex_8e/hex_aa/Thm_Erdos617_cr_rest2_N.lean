-- Prove2me | Theorems.hex_8e.hex_aa.Thm_Erdos617_cr_rest2_N
-- name    : Erdos617.cr_rest2_N
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:20.653174+00:00
-- url     : https://prove2.me/theorems/8eaaec82-a96e-5ed3-a196-268c4b9deea7
-- title:
--   Cross edges from N minus two vertices
-- statement:
--   For distinct $p, q \in N$ and $R = N \setminus\{p,q\}$: $\mathrm{cr}(R,N) = P(R) + \mathrm{dg}(p,R) + \mathrm{dg}(q,R)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Pairs.lean#L70-L83

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.cr_rest2_N {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    cr G (rest2 N p q) N = P G (rest2 N p q) + dg G p (rest2 N p q) + dg G q (rest2 N p q) := by sorry
