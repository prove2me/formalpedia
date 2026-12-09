-- Prove2me | Theorems.hex_c9.hex_b1.Thm_Cycbp_E1
-- name    : Cycbp.E1
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:57:17.764782+00:00
-- url     : https://prove2.me/theorems/c9b11b5b-c371-573c-9425-b16d9777c503
-- title:
--   Step E, (E1): $c_{-i-1}$ is joined to $c_{q-i}$ in $J_{i+1}$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). The near-clique invariant $\mathrm{Cl}(i)$ (`Cycbp.HoldsCl k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for all integers $x\ne y$ in $I_i$, except when one of $x,y$ lies in $\{-i,\,-i+1\}$ and the other lies in $\{j+i-1,\,j+i\}$ (four excluded pairs).
--
--   Let $k\ge5$, let $j\ge2$ be even, and let $i\ge1$ with $j+2i+3\le k$. Assume $\mathrm{Cl}(i)$ holds in $J_i$. Then for every natural number $q$ with $1\le q$ and $q+2\le j+2i+1$,
--   $$c_{-i-1}\,c_{q-i}\in E(J_{i+1}).$$
--
--   This is one of the families of new edges in Step E (from $\mathrm{Cl}(i)$ to $\mathrm{Cl}(i+1)$, even $j$). It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_a9.hex_aa.Def_Cycbp_ChordE

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

section StepE

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
  (hY : j + 2 * i + 3 ≤ k) (H : HoldsCl k j i (by omega))

include hk5 hj2 hje hi hY H

theorem E1 {q : ℕ} (hq1 : 1 ≤ q) (hqN : q + 2 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by sorry

end StepE

end Cycbp
