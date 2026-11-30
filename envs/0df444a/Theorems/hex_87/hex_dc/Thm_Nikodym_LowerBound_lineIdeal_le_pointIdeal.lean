-- Prove2me | Theorems.hex_87.hex_dc.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal
-- name    : Nikodym.LowerBound.lineIdeal_le_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:40:53.360703+00:00
-- url     : https://prove2.me/theorems/87dc99d3-311d-58ab-b2ad-5f4dc42936da
-- title:
--   Lower Bound: line Ideal le point Ideal
-- statement:
--   Blueprint F04: the line `T ↦ b + T v` passes through its points: `λ_{b,v} ≤ 𝔪_{b + a v}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L278-L280
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L278-L280

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineIdeal_le_pointIdeal (a : K) : lineIdeal b v ≤ pointIdeal (b + a • v) := by sorry
