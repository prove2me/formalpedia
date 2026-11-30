-- Prove2me | Theorems.hex_7e.hex_24.Thm_DirectedGlobalMincut_Sampling_path_pieces_log
-- name    : DirectedGlobalMincut.Sampling.path_pieces_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:06.546284+00:00
-- url     : https://prove2.me/theorems/7e24c4ef-500b-5a67-a581-630517ec023f
-- title:
--   A root path meets at most $2\log_2 n+1$ pieces of the heavy-light decomposition
-- statement:
--   Root paths meet logarithmically many heavy-light pieces.
--
--   Let $T$ be a spanning $r$-arborescence on $n$ vertices with its heavy-light decomposition into pieces: maximal heavy chains and singleton light arcs. For every vertex $x$, the number of pieces containing an arc of the root path to $x$ is at most
--
--   $$2\lfloor\log_2 n\rfloor+1 .$$
--
--   The pieces met are the heavy chain starting at $r$, the light arcs on the path, and the heavy chains starting at their heads. Since every fundamental path $P_T(e)$ lies in the union of two root paths, $P_T(e)$ meets $O(\log n)$ pieces. This is the statement of Section 4.4 that every tree path decomposes into $O(\log n)$ heavy paths and light edges.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, step 1, p. 7: 'each path in T can be decomposed into O(log n) heavy paths and O(log n) total intermediate light edges' [ST81]; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
open Classical
namespace DirectedGlobalMincut.Sampling

theorem path_pieces_log {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (x : Fin n) :
    (Finset.univ.filter (fun key => ∃ f ∈ pieceEdges G r T key,
      Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) (G.head f) x)).card ≤
      2 * Nat.log 2 n + 1 := by sorry

end DirectedGlobalMincut.Sampling
