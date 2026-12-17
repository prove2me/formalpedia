-- Prove2me | Theorems.hex_69.hex_d5.Thm_Farhat2026_two_trees
-- name    : Farhat2026.two_trees
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:16:26.59348+00:00
-- url     : https://prove2.me/theorems/69d5e0f6-93e8-5055-a99c-a89de78ad1ce
-- title:
--   Section 3: two trees sharing one quota at depth one and one at the leaves leave a whole path uncovered
-- statement:
--   Take two copies t = 0, 1 of the tree with root edge to a and leaves v, w (vertex 0 is a, vertices 1 and 2 the leaves). If a marking S uses at most one vertex at depth one and at most one leaf in total, then some tree t and leaf l have neither (t, a) nor (t, l) marked.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 3, Figure on two trees and Lemma 1

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem two_trees : ∀ S : Finset (Fin 2 × Fin 3),
    (S.filter (fun p => p.2 = 0)).card ≤ 1 → (S.filter (fun p => p.2 ≠ 0)).card ≤ 1 →
    ∃ t : Fin 2, ∃ l : Fin 3, l ≠ 0 ∧ (t, 0) ∉ S ∧ (t, l) ∉ S := by
  sorry

end Farhat2026
