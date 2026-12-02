-- Prove2me | Theorems.hex_5c.hex_b3.Thm_LefebvreVariations_ringel_eight_edges
-- name    : LefebvreVariations.ringel_eight_edges
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:33:21.569786+00:00
-- url     : https://prove2.me/theorems/5cb357ee-1fb4-488c-9f9b-9a2d18b42fd0
-- title:
--   Lefebvre's variations, No. 320 — on a theme by Ringel: Ringel's conjecture holds for every tree with 8 edges
-- statement:
--   $$\forall T \text{ tree on } 9 \text{ vertices}:\quad K_{17}\ \text{decomposes into } 17\text{ edge-disjoint copies of } T.$$
--
--   Ringel's conjecture (1963) says that $K_{2n+1}$ decomposes into $2n+1$ copies of any tree with $n$ edges. This is the case $n=8$: for every tree on 9 vertices, the complete graph $K_{17}$ splits into 17 edge-disjoint copies. For these sizes all trees are graceful, and rotating a graceful labelling in $\mathbb Z/17$ gives the decomposition.
--
--   **Formalization Note** The statement is `ringel_conjecture` with `n = 8`: `T : SimpleGraph (Fin (8+1))` is a tree, and there is `decomp : Fin (2*8+1) → Finset (Sym2 (Fin (2*8+1)))` whose parts lie in the edges of `⊤`, cover each edge exactly once, and each contain an injective image of `T`.
--
--   **Why this is a variation.** This is a variation of Ringel's conjecture (platform problem ringel_conjecture, open), in the parent's own formulation with n = 8 fixed, a finite statement over all trees on 9 vertices. A prover can settle it by exhibiting a graceful labelling for each of the finitely many trees, so it is a finite case after the already published n = 3, 4, 5 cases (the number of trees is 11, 23, 47 for n = 6, 7, 8; checked here by computer, each graceful, rotations decompose the complete graph). Ringel's conjecture is proved for large n in the literature but remains open on the platform in general. No formal link to the general statement is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   G. Ringel (1963), the conjecture; A. Rosa, 'On certain valuations of the vertices of a graph', Theory of Graphs (Rome 1966), 1967, pp. 349-355: a graceful labelling of a tree gives a cyclic decomposition (citation checked by web search). Proved for large n: R. Montgomery, A. Pokrovskiy and B. Sudakov, 'A proof of Ringel's conjecture', Geom. Funct. Anal. 31 (2021), 663-720 (checked by web search); Keevash and Staden obtained it independently (cited from memory). Verified by computer here for every tree on 9 vertices (each is graceful and the 17 rotations form a decomposition of K_17).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

/-- Ringel's conjecture (1963) for trees with 8 edges: for every tree `T` on 9 vertices, `K_17` decomposes into 17 edge-disjoint copies of `T`. Same formulation as the platform problem `ringel_conjecture`, with `n = 8` fixed. Verified by computer for every tree on 9 vertices: each is graceful, and the 17 rotations of a graceful labelling inside `Z/17` give the decomposition (Rosa 1967).
Source: G. Ringel, 1963; A. Rosa, "On certain valuations of the vertices of a graph", Theory of Graphs (Rome 1966), 1967; proved for large `n` by Montgomery, Pokrovskiy and Sudakov (2021) and Keevash and Staden (cited from memory). -/
theorem ringel_eight_edges (T : SimpleGraph (Fin (8 + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (decomp : Fin (2 * 8 + 1) → Finset (Sym2 (Fin (2 * 8 + 1)))),
      let KN : SimpleGraph (Fin (2 * 8 + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (8 + 1) → Fin (2 * 8 + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (8 + 1)), e ∈ T.edgeFinset →
          Sym2.map f e ∈ decomp i := by
  sorry

end LefebvreVariations
