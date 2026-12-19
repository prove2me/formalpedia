-- Prove2me | Theorems.hex_59.hex_b0.Thm_Erdos617_peel_alpha
-- name    : Erdos617.peel_alpha
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:11.977483+00:00
-- url     : https://prove2.me/theorems/59b0c724-d930-5f29-bd1b-62ea3df2a124
-- title:
--   Removing a K6 lowers the independence number
-- statement:
--   If $W$ is admissible with $\alpha(W) \le s+1$, $s \le 4$, and $B \subseteq W$ is a 6-clique, then $\alpha(W \setminus B) \le s$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L255-L282

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.peel_alpha {W B : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) : AlphaLe G (W \ B) s := by sorry
