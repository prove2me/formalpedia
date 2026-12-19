-- Prove2me | Theorems.hex_96.hex_33.Thm_Erdos617_avg_apply
-- name    : Erdos617.avg_apply
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:45.524157+00:00
-- url     : https://prove2.me/theorems/9633bf37-9727-5b88-94ea-07f40b326808
-- title:
--   Averaging down to q vertices
-- statement:
--   If $P(U)\,q(q-1) < (b+1)|U|(|U|-1)$ and every $q$-subset with $P \le b$ contains a $K_6$, then $U$ contains a $K_6$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Big.lean#L20-L31

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.avg_apply {U : Finset V} (q : ℕ) (hq : q ≤ U.card) (bound : ℕ)
    (havg : P G U * (q * (q - 1)) < (bound + 1) * (U.card * (U.card - 1)))
    (L : ∀ S ⊆ U, S.card = q → P G S ≤ bound → HasK6 G S) : HasK6 G U := by sorry
