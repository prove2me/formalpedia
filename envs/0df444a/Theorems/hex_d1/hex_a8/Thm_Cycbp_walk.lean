-- Prove2me | Theorems.hex_d1.hex_a8.Thm_Cycbp_walk
-- name    : Cycbp.walk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:05:30.518657+00:00
-- url     : https://prove2.me/theorems/d1a8a98d-b356-559c-80ff-b88e1030e77e
-- title:
--   Iterated two-step move: from $uc_j\in H_r$ one gets $uc_{j+2t}\in H_{r+n}$ for $|t|\le n$
-- statement:
--   Let $k\ge 1$ and let $c_0,\dots,c_{k-1}$ be distinct vertices of a vertex set $V$; indices are read modulo $k$, i.e. $c_j:=c_{j \bmod k}$ for every integer $j$. Let $H$ be a graph on $V$ containing the $k$-cycle $C=c_0c_1\cdots c_{k-1}c_0$, that is, $c_jc_{j+1}$ is an edge of $H$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is none of the $c_i$. Let $k\ge3$ and let $u$ be a vertex off the cycle. Here, for a natural number $k$ and a graph $H$, the $C_k$-bootstrap process is the sequence $H_0=H$, $H_{i+1}=H_i\cup\{xy : x\neq y,\ H_i \text{ contains a path on exactly } k \text{ vertices from } x \text{ to } y\}$, so that each round adds simultaneously every pair that would close a copy of the cycle $C_k$. Suppose that for some $r\in\mathbb N$ and $j\in\mathbb Z$, $uc_j$ is an edge of $H_r$. Then for every $n\in\mathbb N$ and every integer $t$ with $-n\le t\le n$,
--
--   $$uc_{j+2t}\in E(H_{r+n}).$$
--
--   This iterates the two-step move and is the basis of the paper's 'two-step walk' lemma, used in the theorem 'a cycle with a vertex attached', which in turn gives the 'close pairs' theorem in the proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

theorem walk (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) :
    ∀ n : ℕ, ∀ t : ℤ, -(n : ℤ) ≤ t → t ≤ n → (proc k H (r + n)).Adj u (cyc hk c (j + 2 * t)) := by sorry

end Walk

end Cycbp
