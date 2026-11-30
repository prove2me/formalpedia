-- Prove2me | Theorems.hex_6a.hex_dd.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4D8_w15
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4D8_w15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:12.674145+00:00
-- url     : https://prove2.me/theorems/6add8e8f-e7f6-54c3-bd12-6fa3b4b7566e
-- title:
--   Certificate check: words of m4D8, group 15
-- statement:
--   Every cyclic word stored in group 15 of the certificate data for the covering m4D8 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4D8.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_2a.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4D8_w15

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4D8_w15 :
    btOK certM4D8W15 = true := by sorry

end PinwheelDensity.ExactRange.Cover
