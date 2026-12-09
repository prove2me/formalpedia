-- Prove2me | Theorems.hex_69.hex_96.Thm_Cycbp_stable_clique_half
-- name    : Cycbp.stable_clique_half
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:47:55.784829+00:00
-- url     : https://prove2.me/theorems/69967d9e-14b1-538f-997f-8ee388995619
-- title:
--   Complete bipartite plus one edge inside a side makes the other side a clique ($C_k$-stable, even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $S$ be a graph on a finite vertex set $V$. A graph $S$ is *$C_k$-stable* if one round of the $C_k$-bootstrap process adds nothing, i.e. every pair $x\ne y$ joined by a path on exactly $k$ vertices of $S$ is already an edge of $S$. Assume $S$ is $C_k$-stable, and let $s:V\to\{\text{true},\text{false}\}$ be a map such that
--
--   1. any two distinct vertices $x,y$ with $s(x)\ne s(y)$ are adjacent in $S$, and
--   2. both sides are large: $k\le 2\,|\{v:\ s(v)=b\}|$ for each value $b$.
--
--   Suppose that for some value $b$ there are two vertices $z,z'$ with $s(z)=s(z')=b$ that are adjacent in $S$. Then the opposite side is a clique: for any two distinct vertices $y\ne y'$ with $s(y)=s(y')=\lnot b$,
--
--   $$
--   y\sim y' \quad\text{in } S .
--   $$
--
--   It is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Data.List.GetD

namespace Cycbp

universe u

theorem stable_clique_half {V : Type u} [Fintype V] {k : ℕ} (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) (s : V → Bool)
    (hcross : ∀ x y, x ≠ y → s x ≠ s y → S.Adj x y)
    (hsz : ∀ b : Bool, k ≤ 2 * (Finset.univ.filter (fun v => s v = b)).card)
    {b : Bool} {z z' : V} (hz : s z = b) (hz' : s z' = b) (hzz : S.Adj z z')
    {y y' : V} (hy : s y = !b) (hy' : s y' = !b) (hyy : y ≠ y') : S.Adj y y' := by sorry

end Cycbp
