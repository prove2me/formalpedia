-- Prove2me | Theorems.hex_83.hex_b4.Thm_Erdos617_P_ge_58
-- name    : Erdos617.P_ge_58
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:34.629736+00:00
-- url     : https://prove2.me/theorems/83b46df2-fcfd-5301-ac1a-8e023f176626
-- title:
--   Eleven vertices, alpha at most 2, no K6: at least 29 edges
-- statement:
--   An 11-vertex set with independence number at most 2 and no $K_6$ spans at least 29 edges. This replaces the use of Brouwer's bound for triangle-free graphs on 11 vertices.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Pairs.lean#L213-L267

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P_ge_58 {U : Finset V} (hU : U.card = 11) (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    58 ≤ P G U := by sorry
