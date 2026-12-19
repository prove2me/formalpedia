-- Prove2me | Theorems.hex_c6.hex_25.Thm_Erdos617_least_colour
-- name    : Erdos617.least_colour
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:27.956482+00:00
-- url     : https://prove2.me/theorems/c625f2db-9c74-5aa8-aca3-1b3adc515fcd
-- title:
--   The least colour class cannot exist, given Brooks
-- statement:
--   Assuming the needed case of Brooks's theorem, there is no admissible graph on 37 vertices with independence number at most 6 and at most 111 edges.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Main.lean#L77-L122

import Mathlib
import Definitions.hex_31.hex_57.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617

theorem Erdos617.least_colour (hB : BrooksSix) (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (hA : Adm G univ) (hαG : AlphaLe G univ 6) (hc : P G univ ≤ 222) : False := by sorry
