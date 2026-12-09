-- Prove2me | Theorems.hex_84.hex_1e.Thm_FranklWang2026_cross_union_prod
-- name    : FranklWang2026.cross_union_prod
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:53:05.972528+00:00
-- url     : https://prove2.me/theorems/841ed4a1-336b-5887-85dc-da6691dbb5c9
-- title:
--   Inequality (2.3): the product form for cross-union pairs
-- statement:
--   For cross-union families G, H of subsets of X, |G| |H| <= 2^(2|X|)/4.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Inequality (2.3)

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem cross_union_prod {α : Type*} [Fintype α] [DecidableEq α] (X : Finset α) (G H : Finset (Finset α))
    (hG : ∀ A ∈ G, A ⊆ X) (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    (G.card : ℝ) * H.card ≤ (2 : ℝ) ^ (2 * X.card) / 4 := by sorry

end FranklWang2026
