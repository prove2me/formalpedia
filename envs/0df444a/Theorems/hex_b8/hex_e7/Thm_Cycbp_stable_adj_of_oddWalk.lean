-- Prove2me | Theorems.hex_b8.hex_e7.Thm_Cycbp_stable_adj_of_oddWalk
-- name    : Cycbp.stable_adj_of_oddWalk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:09:49.654664+00:00
-- url     : https://prove2.me/theorems/b8e7348c-ba91-5539-bf63-cf7c01eb95df
-- title:
--   In a connected $C_k$-stable graph with a $k$-cycle, vertices joined by an odd walk are adjacent (even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $S$ be a connected graph on a finite vertex set $V$ with $|V|\ge k+1$. A graph $S$ is *$C_k$-stable* if one round of the $C_k$-bootstrap process adds nothing, i.e. every pair $x\ne y$ joined by a path on exactly $k$ vertices of $S$ is already an edge of $S$. Assume $S$ is $C_k$-stable, and that $S$ contains a $k$-cycle: an injective map $c:\{0,\dots,k-1\}\to V$ such that, reading indices modulo $k$, $c_j\sim c_{j+1}$ for every $j\in\mathbb Z$.
--
--   Let $x\ne y$ be vertices joined in $S$ by a walk of odd length. Then
--
--   $$
--   x\sim y \quad\text{in } S .
--   $$
--
--   In other words, such a stable graph is complete if it is not bipartite, and complete bipartite otherwise.
--
--   This is the stable-graph form of the even case of the structure result that, in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó, plays the role of their Lemma 3.5. It feeds the description of the final graph of a connected graph containing a $k$-cycle, used for the even-$k$ upper bound.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

universe u

theorem stable_adj_of_oddWalk {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    (heven : Even k) {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hxy : x ≠ y) (w : S.Walk x y) (hw : Odd w.length) :
    S.Adj x y := by sorry

end Cycbp
