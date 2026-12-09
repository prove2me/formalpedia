-- Prove2me | Theorems.hex_d8.hex_16.Thm_Cycbp_stepA_last
-- name    : Cycbp.stepA_last
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:59:05.576052+00:00
-- url     : https://prove2.me/theorems/d8166515-e439-55df-988d-72e35c73993b
-- title:
--   Step A, last round: $\mathrm{Arc}(i)$ with $j+2i+2=k$ gives $\mathrm{Last}(i)$ in $J_{i+1}$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). The invariant $\mathrm{Arc}(i)$ (`Cycbp.HoldsArc k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for every pair of integers $x,y\in I_i$ with $x+y$ odd, except the pairs $\{x,y\}=\{-i,\,j+i\}$ and $\{x,y\}=\{-i+1,\,j+i-1\}$ and, only when $2i+1=j$, the pair $\{x,y\}=\{i-1,\,j-i+1\}$. For natural numbers $i,r$, the property $\mathrm{Last}(i)$ in $J_r$ (`Cycbp.HoldsLast k j i r`) asserts that $c_xc_y$ is an edge of $J_r$ in each of the following cases: (a) $x,y\in I_i$, $x+y$ odd, and $\{x,y\}\ne\{-i,\,j+i\}$; (b) $x=j+i+1$ and $y\in I_i$; (c) $y=j+i+1$ and $x\in I_i$.
--
--   Let $k\ge5$, let $j\ge3$ be odd, and let $i$ be a natural number with $j\le 2i+1$ and $j+2i+2=k$ (so exactly one vertex, $c_{j+i+1}$, lies outside the arc $I_i$). If $\mathrm{Arc}(i)$ holds in $J_i$, then
--   $$\mathrm{Last}(i)\ \text{holds in } J_{i+1}.$$
--
--   This is the last application of Step A in the odd-$j$ case, after which Step L finishes. It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem stepA_last (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
    (hY : j + 2 * i + 2 = k) (H : HoldsArc k j i (by omega)) : HoldsLast k j i (i + 1) (by omega) := by sorry

end Cycbp
