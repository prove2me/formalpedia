-- Prove2me | Theorems.hex_8e.hex_64.Thm_Nikodym_LowerBound_natDegree_lineRes_le
-- name    : Nikodym.LowerBound.natDegree_lineRes_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:53:51.953829+00:00
-- url     : https://prove2.me/theorems/8e64cdfe-8d04-57d1-83ec-9b38fa206650
-- title:
--   Lower Bound: nat Degree line Res le
-- statement:
--   Blueprint F04: `deg (res_{b,v} f) ≤ deg f`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L157-L161
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L157-L161

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.natDegree_lineRes_le (f : MvPolynomial (Fin d) K) :
    (lineRes b v f).natDegree ≤ f.totalDegree := by sorry
