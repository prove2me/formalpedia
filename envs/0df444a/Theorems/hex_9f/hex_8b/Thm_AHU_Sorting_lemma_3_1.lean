-- Prove2me | Theorems.hex_9f.hex_8b.Thm_AHU_Sorting_lemma_3_1
-- name    : AHU.Sorting.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:03.018674+00:00
-- url     : https://prove2.me/theorems/9f8b19fe-aa4f-5274-a088-03f448e6dcab
-- title:
--   Lemma 3.1 — a binary tree of height h has at most 2^h leaves
-- statement:
--   A binary tree of height $h$ has at most $2^h$ leaves.
--
--   Differences from the source: none.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 3.1, p. 86

import Mathlib
import Definitions.hex_02.hex_37.Def_AHU_Sorting_BinTree

namespace AHU.Sorting

/-- **Lemma 3.1** (Aho–Hopcroft–Ullman 1974, p. 86). A binary tree of height `h` has at most
`2^h` leaves. -/
theorem lemma_3_1 (t : BinTree) (h : ℕ) (ht : t.height = h) : t.numLeaves ≤ 2 ^ h := by sorry

end AHU.Sorting
