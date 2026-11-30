-- Prove2me | Theorems.hex_a6.hex_2b.Thm_DirectedGlobalMincut_Sampling_demand_flow_inside_count
-- name    : DirectedGlobalMincut.Sampling.demand_flow_inside_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:46:40.733703+00:00
-- url     : https://prove2.me/theorems/a62b840f-df69-53bb-9b46-458a3c064a0c
-- title:
--   Claim 4.1 counting: $h(V\times S)=|S|$ and $h(S\times S)\le|S|-1$ when $T$ 1-respects $S$
-- statement:
--   The two counting identities in the proof of Claim 4.1.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G=(V,E)$, let $H_T$ be the warm-up flow network of Section 4.1, and let $g_0\ge0$ be a flow on $H_T$ satisfying the demand $d$ ($-1$ at each source $s_v$, $+1$ at each sink $t_f$); capacities are not required. Let $h=g_0|_E$ be its projection to $G$. Then for every set $S\subseteq V$ with $r\notin S$:
--
--   1. the total projected flow entering vertices of $S$ is
--   $$h(V\times S)=\sum_{v\in S}h(\delta^{-}(\{v\}))=|S| ;$$
--   2. if $T$ $1$-respects $S$, the projected flow on arcs inside $S$ satisfies
--   $$h(S\times S)\le|T[S]|=|S|-1 .$$
--
--   Subtracting the two gives $h(\delta^{-}(S))\ge1$ whenever $T$ $1$-respects $S$, the heart of Claim 4.1, which shows $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for all rooted cuts.
--
--   **Formalization Note** $h$ is `warmProjection G r T g`, and $h(V\times S)$, $h(S\times S)$ are sums over arcs of $G$ with head in $S$, respectively both endpoints in $S$. Item 2 is stated as $h(S\times S)+1\le|S|$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, proof of Claim 4.1, p. 6: 'h(V x S) = sum_{v in S} h(delta^-({v})) = |S|' and 'h(S x S) <= |T[S]| = |S| - 1'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem demand_flow_inside_count {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (S : Finset (Fin n)) (hr : r ∉ S) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e ∈ S), warmProjection G r T g e = (S.card : ℝ) ∧
    (OneRespects G T S →
      ∑ e ∈ G.arcs.filter (fun e => G.tail e ∈ S ∧ G.head e ∈ S), warmProjection G r T g e + 1
        ≤ (S.card : ℝ)) := by sorry

end DirectedGlobalMincut.Sampling
