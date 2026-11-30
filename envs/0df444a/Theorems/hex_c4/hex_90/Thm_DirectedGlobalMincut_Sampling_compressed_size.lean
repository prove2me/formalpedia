-- Prove2me | Theorems.hex_c4.hex_90.Thm_DirectedGlobalMincut_Sampling_compressed_size
-- name    : DirectedGlobalMincut.Sampling.compressed_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:27.804272+00:00
-- url     : https://prove2.me/theorems/c4908dcb-3b46-4bcf-832c-a88ad6127659
-- title:
--   The compressed network $H'_T$ has $O(m+n)$ nodes and $O(m\log^2 n)$ arcs
-- statement:
--   Size of the compressed auxiliary network $H'_T$.
--
--   Let $G=(V,E)$ be a directed graph with $n$ vertices and $m$ arc identities, let $r$ be a root, and let $T$ be a spanning $r$-arborescence. Let $H'_T$ be the compressed network of Section 4.4. Its nodes are:
--
--   1. a source $s_v$ for each $v\ne r$;
--   2. a node $y_e$ for each arc $e$;
--   3. a Steiner node for each segment-tree interval over each piece of the heavy-light decomposition of $T$ (maximal heavy chains, and single light edges).
--
--   Its arcs are:
--
--   1. $s_{\mathrm{head}(e)}\to y_e$;
--   2. $y_e$ to the canonical segment-tree cover of the tree path $P_T(e)$ inside each piece;
--   3. parent-to-child arcs inside each segment tree.
--
--   Then, for every capacity vector $q$,
--   $$|V(H'_T)|\le 3n+m\qquad\text{and}\qquad |E(H'_T)|\le 128\,(m+n)\,\big(\lfloor\log_2 n\rfloor+1\big)^2 .$$
--
--   This is the statement "$H'_T$ has $O(m+n)$ nodes and $O(m\log^2 n)$ edges". It rests on two facts: every tree path meets $O(\log n)$ pieces of the heavy-light decomposition, and every interval of a segment tree has a canonical cover of $O(\log n)$ nodes. It is what makes the single maximum-flow call of Lemma 3.1 have size $\tilde O(m)$.
--
--   **Formalization Note** The network is the published `compressedNetwork`; its arc set is the finite set of adjacent node pairs, so the bound counts arcs without multiplicity. The constant $128$ is not optimized.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, steps 1-3 and the sentence 'In total, the network H'_T has O(m+n) nodes and O(m log^2 n) edges', pp. 7-8; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
namespace DirectedGlobalMincut.Sampling

theorem compressed_size {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) :
    Fintype.card (CompressedNode G r T) ≤ 3 * n + m ∧
    (compressedNetwork G r T q).graph.arcs.card ≤ 128 * (m + n) * (Nat.log 2 n + 1) ^ 2 := by sorry

end DirectedGlobalMincut.Sampling
