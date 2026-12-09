-- Prove2me | Theorems.hex_d1.hex_4c.Thm_Cycbp_Arc_finish
-- name    : Cycbp.Arc_finish
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:59:32.117099+00:00
-- url     : https://prove2.me/theorems/d14ccbd8-60d6-5e4f-a973-56c9fed6cd20
-- title:
--   From $\mathrm{Arc}(i_0)$ the graph $J_{(k-2-j)/2+2}$ is complete (odd $k$, odd $j$)
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). The invariant $\mathrm{Arc}(i)$ (`Cycbp.HoldsArc k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for every pair of integers $x,y\in I_i$ with $x+y$ odd, except the pairs $\{x,y\}=\{-i,\,j+i\}$ and $\{x,y\}=\{-i+1,\,j+i-1\}$ and, only when $2i+1=j$, the pair $\{x,y\}=\{i-1,\,j-i+1\}$.
--
--   Let $k\ge5$ be odd, let $j\ge3$ be odd, and let $i_0$ be a natural number with $j\le 2i_0+1$ and $j+2i_0+2\le k$. If $\mathrm{Arc}(i_0)$ holds in $J_{i_0}$, then
--   $$J_{\frac{k-2-j}{2}+2}=K_k,$$
--   the complete graph on $\{0,\dots,k-1\}$. (Here $k-2-j\ge0$ is even, so the index is a natural number.)
--
--   It chains Step A from $i_0$ up to $(k-2-j)/2$, then the last Step A and Step L, completing the odd-$j$ case once a starting $\mathrm{Arc}(i_0)$ is available. It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem Arc_finish (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    {i₀ : ℕ} (hi : j ≤ 2 * i₀ + 1) (hroom : j + 2 * i₀ + 2 ≤ k) (H : HoldsArc k j i₀ (by omega)) :
    JJ k j ((k - 2 - j) / 2 + 2) = ⊤ := by sorry

end Cycbp
