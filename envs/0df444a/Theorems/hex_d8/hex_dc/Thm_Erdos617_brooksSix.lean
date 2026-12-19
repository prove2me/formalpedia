-- Prove2me | Theorems.hex_d8.hex_dc.Thm_Erdos617_brooksSix
-- name    : Erdos617.brooksSix
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:26.661632+00:00
-- url     : https://prove2.me/theorems/d8dcd75e-eabd-5e06-92bc-254f1a56a547
-- title:
--   The case of Brooks's theorem used for r = 6
-- statement:
--   A $K_7$-free graph on 37 vertices with maximum degree at most 6 has an independent set of 7 vertices.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Main.lean#L174-L180

import Mathlib
import Definitions.hex_31.hex_57.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617

theorem Erdos617.brooksSix : BrooksSix := by sorry
