-- Prove2me | Theorems.hex_b7.hex_60.Thm_DirectedGlobalMincut_Sampling_demand_flow_projection_support
-- name    : DirectedGlobalMincut.Sampling.demand_flow_projection_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:48.512436+00:00
-- url     : https://prove2.me/theorems/b7600a19-adfe-4b8e-943f-66759ff43f6a
-- title:
--   Demand flow projection: $(\mathbf 1_T+h)(\delta^-(v))=2$; $h$ avoids loops and arcs into $r$
-- statement:
--   The projection of a demand-satisfying flow in the support-mixing network: in-degree exactly $2$, and no mass on loops or on arcs into the root.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$, let $T$ be a spanning $r$-arborescence, and let $q:E\to\mathbb R$. Let $H_T$ be the support-mixing flow network of Section 4.1, with arcs $a_e=(s_v,y_e)$ for $e=(u,v)\in E$, swap arcs $(y_e,t_f)$ for $f\in P_T(e)$, and demand $-1$ at $s_v$ ($v\ne r$) and $+1$ at $t_f$ ($f\in T$). Let $g_0$ be a nonnegative flow on $H_T$ that satisfies the demands; no capacity bound is needed. Let $h=g_0|_E$, that is, $h(e)=g_0(a_e)$. Then:
--
--   1. for every vertex $v\ne r$, $$(\mathbf 1_T+h)(\delta^-(\{v\}))=2;$$
--   2. $h(e)=0$ for every loop $e$, every arc $e$ entering $r$, and every $e\notin E(G)$.
--
--   Part 1 combines $h(E)=n-1$ with Claim 4.1 through the counting argument of `support_mixing_indegree_two_real`. It shows that the multigraph $\mathbf 1_T+h$ is already exactly balanced like a union of two arborescences before any rounding. Part 2 shows that all of the flow is spent on arcs that can appear in an arborescence.
--
--   **Formalization Note** $H_T$ is `warmNetwork G r T q`, a demand-satisfying flow is `DemandFlow`, and $h$ is `warmProjection G r T g`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1-4.2 (p. 5-6): flow network H_T, projection h = g_0|E, h(E) = n-1 and Claim 4.1; consequence: 1_T + h has in-degree exactly 2 at non-root vertices and h vanishes on loops and on arcs into r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical

namespace DirectedGlobalMincut.Sampling

theorem demand_flow_projection_support {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) :
    (∀ v, v ≠ r → ∑ e ∈ G.enteringArcs {v}, (incidence T e + warmProjection G r T g e) = 2) ∧
      ∀ e, warmProjection G r T g e ≠ 0 →
        e ∈ G.arcs ∧ G.tail e ≠ G.head e ∧ G.head e ≠ r := by sorry

end DirectedGlobalMincut.Sampling
