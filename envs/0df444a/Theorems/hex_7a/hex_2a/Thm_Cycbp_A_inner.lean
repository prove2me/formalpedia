-- Prove2me | Theorems.hex_7a.hex_2a.Thm_Cycbp_A_inner
-- name    : Cycbp.A_inner
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:58:22.022775+00:00
-- url     : https://prove2.me/theorems/7a2a7b6d-5062-5bc8-ad1d-3e479bc7a270
-- title:
--   Step A: odd-sum pairs of $I_i$ other than its endpoints are edges of $J_{i+1}$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   Let $k\ge5$, let $j\ge3$ be odd, and let $i$ be a natural number with $j\le 2i+1$ and $j+2i+2\le k$. For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). The invariant $\mathrm{Arc}(i)$ (`Cycbp.HoldsArc k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for every pair of integers $x,y\in I_i$ with $x+y$ odd, except the pairs $\{x,y\}=\{-i,\,j+i\}$ and $\{x,y\}=\{-i+1,\,j+i-1\}$ and, only when $2i+1=j$, the pair $\{x,y\}=\{i-1,\,j-i+1\}$. Assume $\mathrm{Arc}(i)$ holds.
--
--   Then for all integers $x,y$ with $-i\le x\le j+i$, $-i\le y\le j+i$ and $x+y$ odd, other than $(x,y)=(-i,\,j+i)$ and $(x,y)=(j+i,\,-i)$,
--   $$c_x c_y\in E(J_{i+1}).$$
--
--   So after one more round, every odd-sum pair inside $I_i$ is an edge except the two ends of $I_i$; this covers the pairs excepted in $\mathrm{Arc}(i)$ other than $\{-i,j+i\}$. It is used in Step A (from $\mathrm{Arc}(i)$ to $\mathrm{Arc}(i+1)$, odd $j$). It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

section StepA

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
  (hY : j + 2 * i + 2 ≤ k) (H : HoldsArc k j i (by omega))

include hk5 hj3 hjo hi hY H

theorem A_inner {x y : ℤ} (hx0 : -(i : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + i) (hy0 : -(i : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + i) (hp : (x + y) % 2 = 1) (n1 : ¬ (x = -(i : ℤ) ∧ y = (j : ℤ) + i))
    (n2 : ¬ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepA

end Cycbp
