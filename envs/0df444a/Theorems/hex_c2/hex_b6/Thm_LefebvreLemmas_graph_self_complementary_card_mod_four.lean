-- Prove2me | Theorems.hex_c2.hex_b6.Thm_LefebvreLemmas_graph_self_complementary_card_mod_four
-- name    : LefebvreLemmas.graph_self_complementary_card_mod_four
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:45.358487+00:00
-- url     : https://prove2.me/theorems/c2b6dbdf-e3a6-561c-9a7c-a177e148c5fb
-- title:
--   Self complementary card mod four
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices that is isomorphic to its complement $\overline{G}$. Then $n \equiv 0$ or $n \equiv 1 \pmod 4$.
--
--   (Isomorphic graphs have the same number of edges, so $2|E(G)| = \binom{n}{2}$, i.e. $4 \mid n(n-1)$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   H. Sachs, Über selbstkomplementäre Graphen, Publ. Math. Debrecen 9 (1962), 270-288; G. Ringel, Selbstkomplementäre Graphen, Arch. Math. 14 (1963), 354-358.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Order of a self-complementary graph.** If a finite simple graph on `n` vertices is
isomorphic to its complement, then `n ≡ 0` or `n ≡ 1 (mod 4)`. -/
theorem graph_self_complementary_card_mod_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G ≃g Gᶜ) :
    Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 := by
  sorry

end LefebvreLemmas
