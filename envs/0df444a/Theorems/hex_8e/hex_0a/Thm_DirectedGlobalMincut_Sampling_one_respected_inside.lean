-- Prove2me | Theorems.hex_8e.hex_0a.Thm_DirectedGlobalMincut_Sampling_one_respected_inside
-- name    : DirectedGlobalMincut.Sampling.one_respected_inside
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:22:36.787841+00:00
-- url     : https://prove2.me/theorems/8e0a748b-dee7-59bf-8834-f0ce2e470ba4
-- title:
--   If $T$ 1-respects $S$, then $|T[S]|=|S|-1$ and $P_T(e)\subseteq T[S]$ for $e\in S\times S$
-- statement:
--   Inside a 1-respected rooted cut the tree is spanning.
--
--   Let $T$ be a spanning $r$-arborescence of $G$, and let $S\subseteq V\setminus\{r\}$ be entered by exactly one arc of $T$: $|T\cap\delta^-(S)|=1$. Write $T[S]$ for the set of tree arcs with both endpoints in $S$. Then:
--
--   1. $T[S]$ has exactly $|S|-1$ arcs:
--   $$|T[S]|+1=|S| ;$$
--   2. for every arc $e$ of $G$ with both endpoints in $S$, the fundamental path stays inside $S$:
--   $$P_T(e)\subseteq T[S].$$
--
--   These are the two facts used in the proof of Claim 4.1 to bound $h(S\times S)\le|T[S]|=|S|-1$. Every unit of flow through $y_e$ with $e\in S\times S$ must end at a sink $t_f$ with $f\in T[S]$, and each sink absorbs one unit.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Claim 4.1, p. 6: 'since only one edge in T belongs to delta^-(S), we know T[S] spans S and thus for any e in S x S, the path P_T(e) must be a subset of T[S] ... h(S x S) <= |T[S]| = |S| - 1'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical
namespace DirectedGlobalMincut.Sampling

theorem one_respected_inside {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∉ S) (h1 : OneRespects G T S) :
    (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 = S.card ∧
    ∀ e, G.tail e ∈ S → G.head e ∈ S → ∀ f ∈ pathEdges G T e, G.tail f ∈ S ∧ G.head f ∈ S := by sorry

end DirectedGlobalMincut.Sampling
