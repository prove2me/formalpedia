-- Prove2me | Theorems.hex_d5.hex_53.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal_self
-- name    : Nikodym.LowerBound.lineIdeal_le_pointIdeal_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:54:00.70795+00:00
-- url     : https://prove2.me/theorems/d553a8aa-379c-5683-9570-57eb4dd2df33
-- title:
--   Lower Bound: line Ideal le point Ideal self
-- statement:
--   Blueprint F04: the anchor lies on the line: `λ_{b,v} ≤ 𝔪_b`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L283-L284
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L283-L284

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineIdeal_le_pointIdeal_self : lineIdeal b v ≤ pointIdeal b := by sorry
