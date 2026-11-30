-- Prove2me | Theorems.hex_b6.hex_e8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I7_w18
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:20:57.306251+00:00
-- url     : https://prove2.me/theorems/b6e84d73-5ffa-54c3-af12-34d655dd4995
-- title:
--   Certificate check: words of m4F9I7, group 18
-- statement:
--   Every cyclic word stored in group 18 of the certificate data for the covering m4F9I7 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I7.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5c.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w18

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I7_w18 :
    btOK certM4F9I7W18 = true := by sorry

end PinwheelDensity.ExactRange.Cover
