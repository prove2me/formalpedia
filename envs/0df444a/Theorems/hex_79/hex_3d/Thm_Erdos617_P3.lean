-- Prove2me | Theorems.hex_79.hex_3d.Thm_Erdos617_P3
-- name    : Erdos617.P3
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:41.33449+00:00
-- url     : https://prove2.me/theorems/793d8982-f69e-52ab-86ca-82f46ebae1f8
-- title:
--   18 vertices, alpha at most 3, at most 55 edges: a K6
-- statement:
--   An admissible 18-vertex set with independence number at most 3 and at most 55 edges contains a $K_6$ (Sneiderman's P3).
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Small.lean#L76-L181

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.P3 {W : Finset V} (hA : Adm G W) (hc : W.card = 18) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 110) : HasK6 G W := by sorry
