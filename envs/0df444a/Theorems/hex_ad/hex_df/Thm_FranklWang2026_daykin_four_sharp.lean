-- Prove2me | Theorems.hex_ad.hex_df.Thm_FranklWang2026_daykin_four_sharp
-- name    : FranklWang2026.daykin_four_sharp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:51:34.606226+00:00
-- url     : https://prove2.me/theorems/addff7ae-c2a3-5871-9906-b968d76be1d2
-- title:
--   Theorem 1.5 is sharp for n >= 5
-- statement:
--   For n >= 5 there is a 4-wise union family with minimum degree exactly 2^(n-5) (the Brace and Daykin family with |Z| = 5).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Theorem 1.5, Example 1.2

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem daykin_four_sharp {α : Type*} [Fintype α] [DecidableEq α] (hn : 5 ≤ Fintype.card α) :
    ∃ F : Finset (Finset α), IsRUnion 4 F ∧ minDeg F = 2 ^ (Fintype.card α - 5) := by sorry

end FranklWang2026
