-- Prove2me | Theorems.hex_93.hex_1d.Thm_FranklWang2026_prop_2_5
-- name    : FranklWang2026.prop_2_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:54:09.581836+00:00
-- url     : https://prove2.me/theorems/931d7a4c-8d83-5189-9d53-b10236479cc0
-- title:
--   Proposition 2.5: t_3(F) = 2 and t_2(F) >= 4 give delta(F) < 2^(n-5)
-- statement:
--   For a covering 4-wise union downset in which some three members miss exactly 2 points and any two members miss at least 4 points, the minimum degree is strictly less than 2^(n-5).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Proposition 2.5

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem prop_2_5 {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hcov : IsCovering F)
    (h4 : IsRUnion 4 F) (hd : IsDownset F)
    (ht3 : ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, (A ∪ B ∪ C).card + 2 = Fintype.card α)
    (ht2 : ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 4 ≤ Fintype.card α) :
    (minDeg F : ℝ) < (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by sorry

end FranklWang2026
