-- Prove2me | Theorems.hex_ba.hex_1f.Thm_Nikodym_LowerBound_pow_mul_le_of_mul_le
-- name    : Nikodym.LowerBound.pow_mul_le_of_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:52:20.751968+00:00
-- url     : https://prove2.me/theorems/ba1f072f-f5a7-51bb-a977-0e1a6f1135fc
-- title:
--   Lower Bound: pow mul le of mul le
-- statement:
--   Blueprint C09 (small case): if `q L ≤ X` and `0 < m`, then `L ^ m * q ≤ X ^ m`, since
--   `q ≤ q ^ m`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L50-L54
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/CarrierBound.lean#L50-L54

import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
universe u
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.pow_mul_le_of_mul_le {L X q m : ℕ} (hm : 0 < m) (h : q * L ≤ X) :
    L ^ m * q ≤ X ^ m := by sorry
