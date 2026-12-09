-- Prove2me | Theorems.hex_67.hex_bf.Thm_FranklWang2026_lemma_3_1
-- name    : FranklWang2026.lemma_3_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:51:57.610086+00:00
-- url     : https://prove2.me/theorems/67bf5ff5-cfa4-5311-a09c-ebc4d571eb99
-- title:
--   Lemma 3.1: the Fourier bound on the minimum degree
-- statement:
--   A 4-wise union downset F satisfies delta(F) <= (|F|/2)(1 - sqrt(|F| / 2^(n-1))).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Lemma 3.1

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem lemma_3_1 {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (h4 : IsRUnion 4 F) (hd : IsDownset F) :
    (minDeg F : ℝ) ≤
      (F.card : ℝ) / 2 * (1 - Real.sqrt (F.card / 2 ^ ((Fintype.card α : ℤ) - 1))) := by sorry

end FranklWang2026
