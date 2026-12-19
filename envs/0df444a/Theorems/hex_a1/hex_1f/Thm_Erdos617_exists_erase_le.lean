-- Prove2me | Theorems.hex_a1.hex_1f.Thm_Erdos617_exists_erase_le
-- name    : Erdos617.exists_erase_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:14.291074+00:00
-- url     : https://prove2.me/theorems/a11f0caa-6f52-5146-b07b-92809b43295c
-- title:
--   Deleting a vertex of maximum degree
-- statement:
--   $W$ nonempty has a vertex $v$ with $P(W\setminus v)\cdot|W| + 2P(W) \le P(W)\cdot|W|$: deleting a vertex of maximum degree lowers the edge density.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L21-L33

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.exists_erase_le {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, P G (W.erase v) * W.card + 2 * P G W ≤ P G W * W.card := by sorry
