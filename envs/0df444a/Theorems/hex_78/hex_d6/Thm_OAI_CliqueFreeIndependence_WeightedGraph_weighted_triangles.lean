-- Prove2me | Theorems.hex_78.hex_d6.Thm_OAI_CliqueFreeIndependence_WeightedGraph_weighted_triangles
-- name    : OAI.CliqueFreeIndependence.WeightedGraph.weighted_triangles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T23:09:44.000402+00:00
-- url     : https://prove2.me/theorems/78d6bfa0-1b35-4abc-8d25-f6f516dd142e
-- title:
--   Cross-bounded positive weightings have triangle mass at most a constant times edge mass
-- statement:
--   Let $G$ be a finite simple graph on a finite vertex set $V$, write $u\sim v$ for adjacency and $N(u)=\{v\in V: u\sim v\}$ for the neighbourhood of $u$, and let $w\colon V\to\mathbb{R}$ be a vertex weight. For $A\subseteq V$ put $w(A)=\sum_{v\in A}w_v$. The neighbour mass, common-neighbour mass, edge mass and triangle mass are
--   $$
--   d_w(u)=w\big(N(u)\big),\qquad c_w(u,v)=w\big(N(u)\cap N(v)\big),\qquad E_G(w)=\frac12\sum_{u\sim v}w_uw_v,\qquad T_G(w)=\frac16\sum_{u\in V}w_u\sum_{v\in N(u)}w_v\,c_w(u,v),
--   $$
--   where $\sum_{u\sim v}$ runs over ordered pairs of adjacent vertices. Thus $E_G(w)=\sum_{\{u,v\}\in E(G)}w_uw_v$, and $T_G(w)$ is the sum of $w_uw_vw_z$ over the unordered triangles $\{u,v,z\}$ of $G$.
--
--   For a real constant $C$, the pair $(G,w)$ satisfies the cross-mass bound $\mathrm{CB}(G,w,C)$ if for every real $y\ge1$ and all sets $A,B\subseteq V$ (which may overlap) with $w(A)\le e^{y}$ and $w(B)\le e^{y}$,
--   $$
--   \sum_{u\in A}\sum_{v\in B,\ v\sim u}w_uw_v\;\le\;C\,g_y\big(w(A)\big),\qquad g_y(s)=s\,\Big(y+\max\big\{0,\log(1/s)\big\}\Big).
--   $$
--
--   Let $C\ge1$. Then there is a constant $B>0$, depending only on $C$, such that for every finite simple graph $G$ on a finite vertex set $V$ and every weight $w\colon V\to\mathbb{R}$ with $w_v>0$ for all $v$ that satisfies $\mathrm{CB}(G,w,C)$,
--   $$
--   T_G(w)\le B\,E_G(w).
--   $$
--
--   The cross-mass bound limits the weighted number of edges between two sets of weight at most $e^{y}$ by $C\,g_y$ of the weight of the first set. The theorem turns this into a linear bound of the weighted triangle count by the weighted edge count, with a constant that does not depend on the number of vertices or on the total weight. In the clique-free application, the cross-mass bound is established for maximisers of a variational potential on $K_r$-free graphs. This theorem then supplies the triangle hypothesis $T\le B\,E$ for the maximum-degree independence argument.
--
--   **Formalization Note** The statement quantifies over all finite vertex types in a fixed universe, and $B$ is chosen before the graph. In `growth y s` the conventions $1/0=0$ and $\log0=0$ give $g_y(0)=0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/CliqueFree/TriangleBound.lean#L140-L161

import Mathlib
import Definitions.hex_74.hex_6f.Def_CliqueFreeLog
import Definitions.hex_d0.hex_20.Def_OAI_Combinatorics_CliqueFree_Numerical
import Definitions.hex_a2.hex_19.Def_OAI_Combinatorics_CliqueFree_WeightedGraph
import Definitions.hex_95.hex_e2.Def_OAI_Combinatorics_CliqueFree_Optimizer
import Definitions.hex_13.hex_b6.Def_OAI_Combinatorics_CliqueFree_Lottery
import Definitions.hex_5c.hex_a6.Def_OAI_Combinatorics_CliqueFree_MultiplierLaw
import Definitions.hex_e4.hex_cf.Def_OAI_Combinatorics_CliqueFree_Deletion
import Definitions.hex_1d.hex_a9.Def_OAI_Combinatorics_CliqueFree_FiniteEntropy
import Definitions.hex_dc.hex_f7.Def_OAI_Combinatorics_CliqueFree_EdgeState
import Definitions.hex_e3.hex_45.Def_OAI_Combinatorics_CliqueFree_SparseMultipliers
import Definitions.hex_b3.hex_53.Def_OAI_Combinatorics_CliqueFree_TriangleState
import Definitions.hex_4c.hex_52.Def_OAI_Combinatorics_CliqueFree_Projection
import Definitions.hex_e7.hex_3d.Def_OAI_Combinatorics_CliqueFree_Splitting
import Definitions.hex_47.hex_9c.Def_OAI_Combinatorics_CliqueFree_Reach
import Definitions.hex_ad.hex_bd.Def_OAI_Combinatorics_CliqueFree_FiniteKernel
import Definitions.hex_4f.hex_c4.Def_OAI_Combinatorics_CliqueFree_LocalWalk
import Definitions.hex_5d.hex_04.Def_OAI_Combinatorics_CliqueFree_WalkEntropy
import Definitions.hex_a8.hex_00.Def_OAI_Combinatorics_CliqueFree_FiniteCoupling
import Definitions.hex_2a.hex_1d.Def_OAI_Combinatorics_CliqueFree_VertexSplitting
import Definitions.hex_0c.hex_e1.Def_OAI_Combinatorics_CliqueFree_Peeling

open OAI OAI.CliqueFreeIndependence OAI.CliqueFreeIndependence.WeightedGraph
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Fintype V]

theorem OAI.CliqueFreeIndependence.WeightedGraph.weighted_triangles {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → ℝ),
      (∀ v, 0 < w v) → CrossBound G w C → triangleMass G w ≤ B * edgeMass G w := by sorry
