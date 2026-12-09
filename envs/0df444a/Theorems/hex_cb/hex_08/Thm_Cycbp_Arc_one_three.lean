-- Prove2me | Theorems.hex_cb.hex_08.Thm_Cycbp_Arc_one_three
-- name    : Cycbp.Arc_one_three
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:59:48.901538+00:00
-- url     : https://prove2.me/theorems/cb085c28-2d20-54a1-8625-2bb916733047
-- title:
--   $\mathrm{Arc}(1)$ holds for the chord $j=3$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). The invariant $\mathrm{Arc}(i)$ (`Cycbp.HoldsArc k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for every pair of integers $x,y\in I_i$ with $x+y$ odd, except the pairs $\{x,y\}=\{-i,\,j+i\}$ and $\{x,y\}=\{-i+1,\,j+i-1\}$ and, only when $2i+1=j$, the pair $\{x,y\}=\{i-1,\,j-i+1\}$.
--
--   Let $k\ge5$ and $j=3$. Then $\mathrm{Arc}(1)$ holds in $J_1$. Since $2\cdot1+1=j$, the excluded pairs are $\{-1,4\}$ and $\{0,3\}$ (the second and third exceptions coincide), so explicitly the statement is that
--   $$c_{-1}c_0,\ c_{-1}c_2,\ c_0c_1,\ c_1c_2,\ c_1c_4,\ c_2c_3,\ c_3c_4\ \in E(J_1).$$
--
--   This is the starting point of the chain of $\mathrm{Arc}$ invariants for $j=3$, obtained from the first round. It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem Arc_one_three (hk5 : 5 ≤ k) : HoldsArc k 3 1 (by omega) := by sorry

end Cycbp
