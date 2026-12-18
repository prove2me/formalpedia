-- Prove2me | Theorems.hex_4d.hex_90.Thm_EFXMultigraph_lemma_G_6_poly
-- name    : EFXMultigraph.lemma_G_6_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:34.552597+00:00
-- url     : https://prove2.me/theorems/4d907a87-94b8-59c1-bbe9-0a57d39872dc
-- title:
--   Main case F: reaching FP1–FP8 in polynomial time
-- statement:
--   Let $X$ be an allocation in main case F (Definition 3.3) of a multigraph instance with cancelable valuations. Then we can construct, in polynomial time, an allocation $Y$ which is either a complete EFX allocation, or satisfies the properties FP1–FP8 with respect to some three distinct agents $(k,u,v)$.
--
--   Properties FP1–FP9 are those of Appendix G (p. 59) with respect to agents $(k,u,v)$: FP1 $X$ is height-one; FP2 $k$ is non-resented and only $k$ may hold several unit bundles; FP3 $k$ possesses no $a_{k,p}$ with $p\neq u$; FP4 $v$ weak most-resents $u$ and $a_{v,u}$ is a most valuable unit bundle for $v$; FP5 $X_u \succeq_u (A_u(X)\setminus(E_{u,v}\cup E_{u,k}))\cup b_{v,u}\cup a_{u,k}$; FP6 $X_r\succeq_r A_r(X)\cup b_{k,r}$ for all $k\to r$; FP7 for all $j\to i$ with $j\neq k$, $a_{j,k}\cup D_k(X)\preceq_k X_k$ or $k$ possesses $a_{k,j}$; FP8 $a_{j,r}\cup D_r(X)\preceq_r X_r$ for all $k\to r$ and all $j$ weak most-resenting some agent; FP9 $A_q(X)\cup b_{p,q}\preceq_q X_q$ for all $p\to q$.
--
--   This is Lemma G.6 of the paper in algorithmic form: update rule F1 is applied repeatedly (at most $n$ times, since $v_k(X_k)$ strictly increases and $X_k$ takes one of $n$ possible values), and Lemmas G.4, G.5 and D.2 produce a complete EFX allocation whenever the invariants fail. The paper's proof is algorithmic; the polynomial bound is part of Theorem 3.4.
--
--   **Formalization Note** Stated with the mission's `PolyTimeFrom`; the three agents are required to be distinct.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Lemma G.6 (pp. 61–62)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_6_poly :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1to5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
          FP8 U Y k) := by sorry

end EFXMultigraph
