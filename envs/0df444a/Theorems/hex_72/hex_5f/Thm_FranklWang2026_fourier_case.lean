-- Prove2me | Theorems.hex_72.hex_5f.Thm_FranklWang2026_fourier_case
-- name    : FranklWang2026.fourier_case
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:54:20.524201+00:00
-- url     : https://prove2.me/theorems/725fb866-1535-5b80-8c00-8956c50ccf11
-- title:
--   The Fourier case of Theorem 1.5
-- statement:
--   A 4-wise union downset with |F| <= 7 * 2^(n-6) has minimum degree less than 0.932 * 2^(n-5).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Proof of Theorem 1.5

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem fourier_case {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (h4 : IsRUnion 4 F) (hd : IsDownset F)
    (hcard : (F.card : ℝ) ≤ 7 * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 6)) :
    (minDeg F : ℝ) < 0.932 * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by sorry

end FranklWang2026
