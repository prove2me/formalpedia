-- Prove2me | Theorems.hex_a7.hex_bf.Thm_Cycbp_exists_foldWalk
-- name    : Cycbp.exists_foldWalk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:50:07.708027+00:00
-- url     : https://prove2.me/theorems/a7bf11ce-1935-5d95-9985-8039cd8f62c1
-- title:
--   Any two distinct vertices of a connected non-bipartite graph are joined by an odd fold walk
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$ which is connected and not $2$-colourable (not bipartite), and let $x\neq y$ be vertices. Then there exist a map $u:\mathbb N\to V$ and $L,c\in\mathbb N$ such that $u$ is a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$, and moreover
--
--   $$L \text{ is odd},\qquad c<L\le 2c+1,\qquad \{u_0,u_L\}=\{x,y\},$$
--
--   where the last condition means $(u_0,u_L)=(x,y)$ or $(u_0,u_L)=(y,x)$.
--
--   In the paper's notation, with $\ell=c$ and $\ell'=L-1-c$, the walk reads $v_\ell,\dots,v_0,w_0,\dots,w_{\ell'}$ with $v_j=u_{c-j}$, $w_j=u_{c+1+j}$; the condition $L\le 2c+1$ says $\ell'\le\ell$, and the mirror condition says that both arms are paths and $v_j=w_{j'}$ only if $j=j'$.
--
--   **Role.** This plays the role of the structural claim on shortest odd walks (Claim 6.7 of the paper) in the Lean proof of the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó for non-bipartite graphs; all later steps of that case work with the fold walk only.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

namespace ExistsFoldAux

end ExistsFoldAux

open ExistsFoldAux in
theorem exists_foldWalk {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) {x y : V} (hxy : x ≠ y) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ Odd L ∧ c < L ∧ L ≤ 2 * c + 1 ∧
      ((u 0 = x ∧ u L = y) ∨ (u 0 = y ∧ u L = x)) := by sorry

end Cycbp
