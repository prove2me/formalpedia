-- Prove2me | Theorems.hex_bb.hex_46.Thm_Erdos617_clq_of_P
-- name    : Erdos617.clq_of_P
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:44.154614+00:00
-- url     : https://prove2.me/theorems/bb465b71-0a73-5063-971f-08b4270d113b
-- title:
--   A set with all edges present is a clique
-- statement:
--   If $|S|(|S|-1) \le P(S)$ then $S$ is a clique.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Pairs.lean#L98-L114

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.clq_of_P {S : Finset V} (h : S.card * (S.card - 1) ≤ P G S) : Clq G S := by sorry
