-- Prove2me | Theorems.hex_6b.hex_ba.Thm_DirectedGlobalMincut_Sampling_hall_condition_swap
-- name    : DirectedGlobalMincut.Sampling.hall_condition_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:24:57.50905+00:00
-- url     : https://prove2.me/theorems/6bba42a6-8fc9-546c-8837-d5a2cea3beca
-- title:
--   Hall's condition in $H_{R,T}$: $|N(F)|\ge|F|$ for every $F\subseteq T$
-- statement:
--   Hall's condition for the swap graph $H_{R,T}$.
--
--   Let $T$ and $R$ be spanning $r$-arborescences of a directed graph $G$. For an arc $e$, let $P_T(e)$ be the set of tree arcs on the undirected path in $T$ between the endpoints of $e$. In the bipartite graph $H_{R,T}$, an arc $e\in R$ is joined to a tree arc $f\in T$ when $f\in P_T(e)$. Then for every set $F\subseteq T$ of tree arcs, its neighbourhood
--   $$N(F)=\{\,e\in R:\ P_T(e)\cap F\neq\emptyset\,\}$$
--   satisfies
--   $$|N(F)|\ge|F| .$$
--
--   This is Hall's condition verified in the proof of Claim 4.2. Together with $|R|=|T|=n-1$, it gives a perfect matching of $H_{R,T}$, i.e. a simultaneous assignment of each arc of $R$ to a tree arc it can replace. That matching produces a flow in $H_T$ with projection $\mathbf 1_R$.
--
--   **Formalization Note** $P_T(e)$ is `pathEdges G T e`; $N(F)$ is the filter of $R$ by "$P_T(e)$ meets $F$".
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, proof of Claim 4.2, p. 7: 'For F ⊆ E(T), let N(F) ⊆ E(R) be the in-neighbors of F in H_{R,T}. ... As R connects these components, |N(F)| >= |F|'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem hall_condition_swap {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hR : IsTree G r R) (F : Finset (Fin m)) (hF : F ⊆ T) :
    F.card ≤ (R.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e)).card := by sorry

end DirectedGlobalMincut.Sampling
