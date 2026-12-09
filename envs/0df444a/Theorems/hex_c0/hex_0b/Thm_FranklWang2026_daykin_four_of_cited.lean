-- Prove2me | Theorems.hex_c0.hex_0b.Thm_FranklWang2026_daykin_four_of_cited
-- name    : FranklWang2026.daykin_four_of_cited
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:51:10.911109+00:00
-- url     : https://prove2.me/theorems/c00b0771-13e5-5c63-b76f-c0e90df405ee
-- title:
--   Theorem 1.5 from the two cited theorems
-- statement:
--   Assuming Theorem 2.1 (Frankl 1991) and Theorem 1.3(ii) (Frankl 2019), which the paper cites, every 4-wise union family has minimum degree at most 2^(n-5).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Theorem 1.5 and its proof

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem daykin_four_of_cited {α : Type*} [Fintype α] [DecidableEq α] (H21 : CitedThm21 α) (H13 : CitedThm13ii α)
    (F : Finset (Finset α)) (h4 : IsRUnion 4 F) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by sorry

end FranklWang2026
