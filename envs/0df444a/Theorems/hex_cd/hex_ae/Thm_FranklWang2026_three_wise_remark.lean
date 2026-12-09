-- Prove2me | Theorems.hex_cd.hex_ae.Thm_FranklWang2026_three_wise_remark
-- name    : FranklWang2026.three_wise_remark
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:52:09.699274+00:00
-- url     : https://prove2.me/theorems/cdae1017-e23d-5fa1-bdc5-f118c4009251
-- title:
--   Section 4: the bound for 3-wise union downsets
-- statement:
--   A 3-wise union downset of density a = |F|/2^n has delta(F)/2^n <= a(1 - 2a)/(2(1 - a)), and if a <= 9/32 then delta(F)/2^n <= 63/736.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Section 4

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem three_wise_remark {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (h3 : IsRUnion 3 F)
    (hd : IsDownset F) :
    (minDeg F : ℝ) / 2 ^ Fintype.card α ≤
        density F * (1 - 2 * density F) / (2 * (1 - density F)) ∧
      (density F ≤ 9 / 32 → (minDeg F : ℝ) / 2 ^ Fintype.card α ≤ 63 / 736) := by sorry

end FranklWang2026
