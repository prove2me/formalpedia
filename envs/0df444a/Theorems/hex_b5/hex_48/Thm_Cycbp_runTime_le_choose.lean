-- Prove2me | Theorems.hex_b5.hex_48.Thm_Cycbp_runTime_le_choose
-- name    : Cycbp.runTime_le_choose
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:47:19.499236+00:00
-- url     : https://prove2.me/theorems/b54864cd-076c-5702-8cff-e2451ea8c279
-- title:
--   The running time is at most $\binom{|V|}{2}$
-- statement:
--   Let $k$ be any natural number and let $H$ be a graph on a finite vertex set $V$. Here the $C_k$-bootstrap process is the following: from a graph $G$ one round produces the graph $G'$ in which two vertices $x,y$ are adjacent if they are adjacent in $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices (that is, $k-1$ edges) from $x$ to $y$, so that adding $xy$ closes a copy of $C_k$. Write $G_i$ for the graph after $i$ rounds, with $G_0=G$ (`Cycbp.proc k G i`). The running time $\tau_k(H)$ (`Cycbp.runTime k H`) is the least $i$ with $H_i=H_{i+1}$. Then
--
--   $$
--   \tau_k(H)\le\binom{|V|}{2}.
--   $$
--
--   In the Lean proof of the even-$k$ upper bound of Theorem 1.2 of Fabian, Morris and Szabó, it bounds the running time on components with exactly $k$ vertices and provides an explicit stabilisation time in the structure lemma for graphs containing a $k$-cycle.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Cycbp

universe u

theorem runTime_le_choose {V : Type u} [Fintype V] (k : ℕ) (H : SimpleGraph V) :
    runTime k H ≤ (Fintype.card V).choose 2 := by sorry

end Cycbp
