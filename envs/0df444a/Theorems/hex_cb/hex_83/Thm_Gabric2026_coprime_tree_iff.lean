-- Prove2me | Theorems.hex_cb.hex_83.Thm_Gabric2026_coprime_tree_iff
-- name    : Gabric2026.coprime_tree_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:43:41.560144+00:00
-- url     : https://prove2.me/theorems/cb834f58-7393-5061-b62a-3e57dc05117e
-- title:
--   Lemma 4: the vertices of the tree B are exactly the coprime pairs
-- statement:
--   A pair (a,b) of positive integers is a vertex of the tree B rooted at (1,1) with children (i0, i0+i1) and (i0+i1, i1) iff gcd(a,b) = 1.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 4

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem coprime_tree_iff (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.Coprime a b ↔ ∃ p : List Bool, nodeOf p = (a, b) := by
  sorry

end Gabric2026
