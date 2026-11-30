-- Prove2me | Theorems.hex_a3.hex_4a.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I10_w29
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w29
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:44.842403+00:00
-- url     : https://prove2.me/theorems/a34a403b-61e3-5c5c-8562-cc9c32275e6f
-- title:
--   Certificate check: words of m4F9I10, group 29
-- statement:
--   Every cyclic word stored in group 29 of the certificate data for the covering m4F9I10 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I10.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_44.hex_7e.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w29

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I10_w29 :
    btOK certM4F9I10W29 = true := by sorry

end PinwheelDensity.ExactRange.Cover
