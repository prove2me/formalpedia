-- Prove2me | Theorems.hex_ae.hex_8f.Thm_FranklWang2026_brace_daykin
-- name    : FranklWang2026.brace_daykin
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:52:20.573222+00:00
-- url     : https://prove2.me/theorems/ae8fb841-79bd-5945-bf48-176a06f35612
-- title:
--   Example 1.2: the Brace and Daykin family
-- statement:
--   If |Z| = r + 1 then B_Z = {B : |B cap Z| <= 1} is r-wise union, has (r + 2) 2^(n-r-1) members, and has minimum degree 2^(n-r-1).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Example 1.2

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem brace_daykin {α : Type*} [Fintype α] [DecidableEq α] (Z : Finset α) (r : ℕ) (hZ : Z.card = r + 1) :
    IsRUnion r (braceDaykin Z) ∧
      (braceDaykin Z).card = (r + 2) * 2 ^ (Fintype.card α - (r + 1)) ∧
      minDeg (braceDaykin Z) = 2 ^ (Fintype.card α - (r + 1)) := by sorry

end FranklWang2026
