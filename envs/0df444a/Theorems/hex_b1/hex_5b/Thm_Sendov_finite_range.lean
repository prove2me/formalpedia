-- Prove2me | Theorems.hex_b1.hex_5b.Thm_Sendov_finite_range
-- name    : Sendov.finite_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T20:29:10.523886+00:00
-- url     : https://prove2.me/theorems/b15b2a92-d3e6-40d6-b9b4-2404e5ed14c4
-- title:
--   Sendov: finite range
-- statement:
--   **The finite-range claim.**  The right-hand side of equation `stat` of the blog post is
--   strictly less than `1` on the range of degrees and of `α` left open there, that is, on
--   `5 ≤ n ≤ 97`, `0 ≤ α ≤ 17`, subject to the feasibility constraint `c ^ 2 ≤ A`.
--
--   This is the original challenge statement.  It is a special case of `finite_range_le_100`,
--   which covers three more degrees: the finite certification was pushed from `97` to `100` so
--   that it meets the large-degree argument of `Sendov.LargeDegree` with room to spare.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Cover.lean#L168-L171
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Cover.lean#L168-L171

import Definitions.hex_a1.hex_85.Def_Sendov_FiniteRange_Degree5
import Definitions.hex_1f.hex_55.Def_Sendov_FiniteRange_Degree7
import Definitions.hex_05.hex_ef.Def_Sendov_FiniteRange_Degree6_6
import Definitions.hex_95.hex_57.Def_Sendov_FiniteRange_Degree8_9
import Definitions.hex_aa.hex_9e.Def_Sendov_FiniteRange_Degree10_11
import Definitions.hex_37.hex_b1.Def_Sendov_FiniteRange_Degree12_13
import Definitions.hex_45.hex_b2.Def_Sendov_FiniteRange_Degree14_15
import Definitions.hex_08.hex_35.Def_Sendov_FiniteRange_Degree16_18
import Definitions.hex_27.hex_01.Def_Sendov_FiniteRange_Degree18_20
import Definitions.hex_04.hex_f6.Def_Sendov_FiniteRange_Degree20_22
import Definitions.hex_25.hex_7f.Def_Sendov_FiniteRange_Degree22_24
import Definitions.hex_ea.hex_aa.Def_Sendov_FiniteRange_Degree24_26
import Definitions.hex_b3.hex_6d.Def_Sendov_FiniteRange_Degree26_27
import Definitions.hex_ea.hex_34.Def_Sendov_FiniteRange_Degree28_29
import Definitions.hex_ff.hex_8a.Def_Sendov_FiniteRange_Degree30_31
import Definitions.hex_e3.hex_c3.Def_Sendov_FiniteRange_Degree32_33
import Definitions.hex_8b.hex_59.Def_Sendov_FiniteRange_Degree34_35
import Definitions.hex_ae.hex_38.Def_Sendov_FiniteRange_Degree36_37
import Definitions.hex_31.hex_71.Def_Sendov_FiniteRange_Degree38_39
import Definitions.hex_16.hex_91.Def_Sendov_FiniteRange_Degree40_41
import Definitions.hex_bf.hex_41.Def_Sendov_FiniteRange_Degree42_43
import Definitions.hex_35.hex_67.Def_Sendov_FiniteRange_Degree44_45
import Definitions.hex_89.hex_98.Def_Sendov_FiniteRange_Degree46_47
import Definitions.hex_bd.hex_23.Def_Sendov_FiniteRange_Degree48_49
import Definitions.hex_5f.hex_83.Def_Sendov_FiniteRange_Degree50_51
import Definitions.hex_3b.hex_93.Def_Sendov_FiniteRange_Degree52_53
import Definitions.hex_79.hex_78.Def_Sendov_FiniteRange_Degree54_55
import Definitions.hex_7d.hex_01.Def_Sendov_FiniteRange_Degree56_58
import Definitions.hex_9a.hex_7e.Def_Sendov_FiniteRange_Degree58_60
import Definitions.hex_2c.hex_88.Def_Sendov_FiniteRange_Degree60_63
import Definitions.hex_ec.hex_2a.Def_Sendov_FiniteRange_Degree64_69
import Definitions.hex_ba.hex_a6.Def_Sendov_FiniteRange_Degree70_79
import Definitions.hex_3f.hex_02.Def_Sendov_FiniteRange_Degree80_100
import Definitions.hex_f1.hex_ce.Def_Sendov_FiniteRange_Cover
import Theorems.hex_36.hex_f9.Thm_Sendov_B10_11_finite_range
import Theorems.hex_a8.hex_4c.Thm_Sendov_B12_13_finite_range
import Theorems.hex_15.hex_21.Thm_Sendov_B14_15_finite_range
import Theorems.hex_81.hex_85.Thm_Sendov_B16_18_finite_range
import Theorems.hex_30.hex_9c.Thm_Sendov_B18_20_finite_range
import Theorems.hex_b7.hex_ed.Thm_Sendov_B20_22_finite_range
import Theorems.hex_fb.hex_06.Thm_Sendov_B22_24_finite_range
import Theorems.hex_1b.hex_ac.Thm_Sendov_B24_26_finite_range
import Theorems.hex_41.hex_d7.Thm_Sendov_B26_27_finite_range
import Theorems.hex_cb.hex_09.Thm_Sendov_B28_29_finite_range
import Theorems.hex_b5.hex_cf.Thm_Sendov_B30_31_finite_range
import Theorems.hex_fe.hex_45.Thm_Sendov_B32_33_finite_range
import Theorems.hex_2b.hex_00.Thm_Sendov_B34_35_finite_range
import Theorems.hex_c2.hex_9b.Thm_Sendov_B36_37_finite_range
import Theorems.hex_78.hex_dd.Thm_Sendov_B38_39_finite_range
import Theorems.hex_82.hex_cd.Thm_Sendov_B40_41_finite_range
import Theorems.hex_6a.hex_7d.Thm_Sendov_B42_43_finite_range
import Theorems.hex_ad.hex_2e.Thm_Sendov_B44_45_finite_range
import Theorems.hex_c8.hex_82.Thm_Sendov_B46_47_finite_range
import Theorems.hex_ca.hex_25.Thm_Sendov_B48_49_finite_range
import Theorems.hex_e4.hex_09.Thm_Sendov_B50_51_finite_range
import Theorems.hex_4d.hex_4a.Thm_Sendov_B52_53_finite_range
import Theorems.hex_81.hex_86.Thm_Sendov_B54_55_finite_range
import Theorems.hex_81.hex_e6.Thm_Sendov_B56_58_finite_range
import Theorems.hex_4b.hex_9b.Thm_Sendov_B58_60_finite_range
import Theorems.hex_58.hex_10.Thm_Sendov_B60_63_finite_range
import Theorems.hex_1a.hex_60.Thm_Sendov_B64_69_finite_range
import Theorems.hex_ac.hex_49.Thm_Sendov_B6_6_finite_range
import Theorems.hex_16.hex_4f.Thm_Sendov_B70_79_finite_range
import Theorems.hex_99.hex_0b.Thm_Sendov_B80_100_finite_range
import Theorems.hex_61.hex_70.Thm_Sendov_B8_9_finite_range

set_option autoImplicit false
open Sendov
variable {α : ℝ}

theorem Sendov.finite_range (n : ℕ) (α : ℝ) (hn : 5 ≤ n) (hn' : n ≤ 97)
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) :
    R n α < 1 := by sorry
