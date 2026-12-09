-- Prove2me | Theorems.hex_81.hex_59.Thm_FranklWang2026_cross_union_bound
-- name    : FranklWang2026.cross_union_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:52:55.077557+00:00
-- url     : https://prove2.me/theorems/81599c64-5037-5ecd-863b-7f35d4c0c7d3
-- title:
--   Observation 2.6: cross-union pairs and their equality case
-- statement:
--   If G, H are families of subsets of X with G cup H != X for all G in G, H in H, then |G| + |H| <= 2^|X|, and in case of equality with both nonempty some G cup H misses exactly one point of X.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Observation 2.6

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem cross_union_bound {α : Type*} [Fintype α] [DecidableEq α] (X : Finset α) (G H : Finset (Finset α))
    (hG : ∀ A ∈ G, A ⊆ X) (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    G.card + H.card ≤ 2 ^ X.card ∧
      (G.Nonempty → H.Nonempty → G.card + H.card = 2 ^ X.card →
        ∃ A ∈ G, ∃ B ∈ H, (A ∪ B).card + 1 = X.card) := by sorry

end FranklWang2026
