-- Prove2me | Theorems.hex_bd.hex_63.Thm_DirectedGlobalMincut_Sampling_one_respects_iff_inside_count
-- name    : DirectedGlobalMincut.Sampling.one_respects_iff_inside_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:49:09.005159+00:00
-- url     : https://prove2.me/theorems/bd6357b3-68c2-56f3-a6e1-e9daa8440ca0
-- title:
--   $T$ 1-respects $S$ $\iff$ $|T\cap E(S)|=|S|-1$ (the maximum)
-- statement:
--   An arborescence 1-respects a rooted set exactly when it has the maximum possible number of arcs inside it.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $S\subseteq V\setminus\{r\}$. Write $E(S)$ for the set of arcs with both endpoints in $S$. Then:
--
--   1. $T$ 1-respects $S$, i.e. $|T\cap\delta^-(S)|=1$, if and only if $|T\cap E(S)|=|S|-1$;
--   2. if $S\ne\emptyset$, then $|T\cap E(S)|\le|S|-1$.
--
--   So 1-respecting means that $T$ restricted to $S$ is as connected as possible: its arcs inside $S$ form a spanning arborescence of $S$. This is the converse direction of the first part of `one_respected_inside`. It follows from `tree_arcs_count_identity` together with `arborescence_crosses`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (1-respecting: |T ∩ delta^-(S)| = 1, p. 2); characterization of 1-respecting by the number of tree arcs inside S; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respects_iff_inside_count {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∉ S) :
    (OneRespects G T S ↔
      (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 = S.card) ∧
    (S.Nonempty → (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 ≤ S.card) := by sorry

end DirectedGlobalMincut.Sampling
