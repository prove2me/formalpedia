-- Prove2me | Theorems.hex_5e.hex_11.Thm_DirectedGlobalMincut_Sampling_warm_network_size
-- name    : DirectedGlobalMincut.Sampling.warm_network_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:44.094145+00:00
-- url     : https://prove2.me/theorems/5e1156a1-87db-5ce7-9d27-b51ae7fa9584
-- title:
--   Size of $H_T$: $|E(H_T)|=|E\setminus\delta^-(r)|+\sum_e|P_T(e)|\le mn$
-- statement:
--   The size of the warm-up flow network $H_T$.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$ with $n$ vertices and $m$ arc identities, and let $H_T$ be the flow network of Section 4.1. It has a capacity arc $a_e=(s_{\mathrm{head}(e)},y_e)$ for each arc $e$ of $G$ not entering $r$, and an auxiliary arc $(y_e,t_f)$ for each $f\in P_T(e)$, the tree path between the endpoints of $e$. Then
--   $$|E(H_T)|=\big|\{e\in E(G):\mathrm{head}(e)\neq r\}\big|+\sum_{e\in E(G)}|P_T(e)| ,$$
--   and in particular
--   $$|E(H_T)|\le m\,n .$$
--
--   The second summand can be of order $mn$, because each tree path may have up to $n-1$ arcs. This is why the source calls $H_T$ "too large to be used efficiently" and replaces the auxiliary arcs by heavy-light decompositions and segment trees, obtaining the compressed network $H'_T$ with $O(m\log^2n)$ arcs.
--
--   **Formalization Note** The source $s_r$ is omitted in the formal network, so arcs entering $r$ have no capacity arc. $P_T(e)$ is `pathEdges G T e`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4, p. 4-5: 'we first describe a simple flow network H_T which has all the desired properties, except it is too large to be used efficiently', and Section 4.1 (arcs a_e = (s_v, y_e) and a_(e,f) = (y_e, t_f) for f in P_T(e)); exact arc count and the O(mn) bound; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem warm_network_size {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph.arcs.card =
      (G.arcs.filter (fun e => G.head e ≠ r)).card + ∑ e ∈ G.arcs, (pathEdges G T e).card ∧
    (warmNetwork G r T q).graph.arcs.card ≤ m * n := by sorry

end DirectedGlobalMincut.Sampling
