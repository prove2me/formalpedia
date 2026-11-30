-- Prove2me | Theorems.hex_bd.hex_3f.Thm_DirectedGlobalMincut_Sampling_heavy_light_partition
-- name    : DirectedGlobalMincut.Sampling.heavy_light_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:55.641439+00:00
-- url     : https://prove2.me/theorems/bd3fe76c-7b2b-4814-ac6a-2377cfdac5c9
-- title:
--   Heavy-light decomposition: heavy children are unique and the pieces partition $T$
-- statement:
--   The heavy-light decomposition of an arborescence is well defined.
--
--   Let $T$ be a spanning $r$-arborescence, and call a tree arc $f$ heavy if the subtree below $\mathrm{head}(f)$ contains more than half of the vertices below $\mathrm{tail}(f)$. The pieces of the decomposition are the maximal heavy chains, each starting at $r$ or at the head of a light arc, together with the singleton light arcs. Then:
--
--   1. every vertex has at most one heavy child arc, so heavy arcs form vertex-disjoint downward chains;
--   2. every piece consists of arcs of $T$;
--   3. every arc of $T$ belongs to exactly one piece.
--
--   This is the decomposition used in Section 4.4 to compress the auxiliary network $H_T$: one segment tree is built per piece.
--
--   **Formalization Note** Pieces are indexed by `PieceKey n m = Fin n ⊕ Fin m`: a heavy chain by its top vertex, a light arc by itself (published `pieceEdges`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, step 1, p. 7 ('Compute a heavy-light decomposition of the tree T' [ST81]) and Figure 4, p. 9; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
namespace DirectedGlobalMincut.Sampling

theorem heavy_light_partition {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) :
    (∀ e₁ e₂, e₁ ∈ heavyEdges G T → e₂ ∈ heavyEdges G T → G.tail e₁ = G.tail e₂ → e₁ = e₂) ∧
    (∀ key f, f ∈ pieceEdges G r T key → f ∈ T) ∧
    (∀ f ∈ T, ∃! key, f ∈ pieceEdges G r T key) := by sorry

end DirectedGlobalMincut.Sampling
