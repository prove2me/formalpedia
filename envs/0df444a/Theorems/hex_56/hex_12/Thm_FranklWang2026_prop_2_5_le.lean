-- Prove2me | Theorems.hex_56.hex_12.Thm_FranklWang2026_prop_2_5_le
-- name    : FranklWang2026.prop_2_5_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:53:57.391361+00:00
-- url     : https://prove2.me/theorems/561278ea-6f75-5f5e-852d-e3cd3cc3b216
-- title:
--   Proposition 2.5, non-strict form
-- statement:
--   If a 4-wise union family has three members whose union misses exactly 2 points, then its minimum degree is at most 2^(n-5).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Proposition 2.5

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem prop_2_5_le {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (h4 : IsRUnion 4 F)
    (A B C : Finset α) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (h2 : (A ∪ B ∪ C).card + 2 = Fintype.card α) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by sorry

end FranklWang2026
