-- Prove2me | Theorems.hex_a4.hex_82.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I4_w17
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:00.45342+00:00
-- url     : https://prove2.me/theorems/a4822f54-64ed-5922-97ac-ac9c4c17562b
-- title:
--   Certificate check: words of m4F9I4, group 17
-- statement:
--   Every cyclic word stored in group 17 of the certificate data for the covering m4F9I4 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I4.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_32.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w17

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I4_w17 :
    btOK certM4F9I4W17 = true := by sorry

end PinwheelDensity.ExactRange.Cover
