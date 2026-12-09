-- Prove2me | Theorems.hex_c6.hex_49.Thm_Cycbp_P_inner
-- name    : Cycbp.P_inner
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:00:23.405166+00:00
-- url     : https://prove2.me/theorems/c6492a65-ae67-55e4-b244-5a6bf278b029
-- title:
--   Step P: bichromatic non-gap pairs of $W_i$ are edges of $J_{i+1}$
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   Call a pair of integers $x,y$ *bichromatic* (`Cycbp.BicP j x y`) if either $x,y$ lie on the same side of $j/2$ (both $2x<j,\,2y<j$, or both $2x>j,\,2y>j$) and $x+y$ is odd, or they lie on opposite sides ($2x<j<2y$ or $2y<j<2x$) and $x+y+j$ is even. Equivalently: colour $c_x$ by $x \bmod 2$ if $2x<j$ and by $(x-j+1)\bmod 2$ if $2x>j$ (leaving it uncoloured if $2x=j$); the pair is bichromatic when both are coloured with different colours. For $i\in\mathbb N$ let $W_i=[-i,i]\cup[j-i,\,j+i]$ (integer intervals), and call the pairs $\{l,\,j-l\}$ and $\{-l,\,j+l\}$ the *gap pairs of level $l$*. The invariant $\mathrm{Bip}(i)$ (`Cycbp.HoldsBip k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for all integers $x,y\in W_i$ such that $\{x,y\}$ is bichromatic and is a gap pair neither of level $i$ nor of level $i-1$.
--
--   Let $k\ge5$, let $i\ge1$ with $2i+2\le j$ and $2j+1\le k$, and assume $\mathrm{Bip}(i)$ holds in $J_i$. Then for all integers $x,y\in W_i$ such that $\{x,y\}$ is bichromatic and is not a gap pair of level $i$,
--   $$c_x c_y\in E(J_{i+1}).$$
--
--   So after one more round the gap pairs of level $i-1$ excepted in $\mathrm{Bip}(i)$ have also appeared. It is used in Step P (from $\mathrm{Bip}(i)$). It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H

theorem P_inner {x y : ℤ} (hx : Wm j i x) (hy : Wm j i y) (hb : BicP j x y) (hg : ¬ Gap j i x y) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by sorry

end StepP

end Cycbp
