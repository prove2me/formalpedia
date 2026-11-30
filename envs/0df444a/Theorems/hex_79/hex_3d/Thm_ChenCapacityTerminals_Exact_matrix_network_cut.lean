-- Prove2me | Theorems.hex_79.hex_3d.Thm_ChenCapacityTerminals_Exact_matrix_network_cut
-- name    : ChenCapacityTerminals.Exact.matrix_network_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:10.802784+00:00
-- url     : https://prove2.me/theorems/793d50e5-d953-5035-92d1-253f36cb0873
-- title:
--   Capacity matrices as networks: the complete arc-record network has cut $f(X)=\sum_{v\in X}\sum_{u\notin X}c(u,v)$
-- statement:
--   This is a bridge between capacity matrices and the mission's arc-record networks. The source works with "a finite directed graph ... with nonnegative capacities" and writes its cut function as the weight entering a set ("the incoming-cut convention"). Many of its examples (Section 3 Figure 1, the trace example of Section 4.1, Appendices A and B) are most naturally given by a capacity matrix on a small vertex set.
--
--   Let $n\in\mathbb N$ and let $c:\{0,\dots,n-1\}^2\to\mathbb R$ be a capacity matrix. Let $G$ be the network on the vertex labels $0,\dots,n-1$ with one arc record $u\to v$ of capacity $c(u,v)$ for every ordered pair $(u,v)$, loops included. Then:
--   1. the cut function of $G$ is the entering capacity of the matrix:
--   $$
--   f_G(X)=\sum_{v\in X}\ \sum_{u\notin X}c(u,v)\qquad\text{for every }X\subseteq\{0,\dots,n-1\};
--   $$
--   2. every vertex set of $G$ is (the image of) a subset of $\mathrm{Fin}\,n$;
--   3. $G$ is valid exactly when every entry of $c$ is nonnegative.
--
--   This lets a claim about entering capacities on a finite vertex type be restated on the mission's `Network`, with its rooted, fixed-pair and global optimality predicates.
--
--   **Formalization Note.** Vertices are `Fin n`, embedded in $\mathbb N$ by `Fin.val`; zero entries give zero-capacity records, which do not change any cut.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2 (incoming-cut convention f(X) = weight entering X) and the matrix-specified examples of Section 3 (Figure 1) and Section 4.1 (trace example).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact

theorem matrix_network_cut (n : ℕ) (cap : Fin n → Fin n → ℝ) :
    let G : Network := ⟨(univ : Finset (Fin n)).image Fin.val,
      (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- the cut of (the image of) X is the capacity entering X in the matrix
    (∀ X : Finset (Fin n), cut G (X.image Fin.val) = ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v) ∧
    -- every vertex subset is the image of its preimage
    (∀ Y ⊆ G.vertices, Y = (univ.filter fun v : Fin n => v.val ∈ Y).image Fin.val) ∧
    -- validity is exactly nonnegativity of the matrix
    (G.Valid ↔ ∀ u v, 0 ≤ cap u v) := by sorry

end ChenCapacityTerminals.Exact
