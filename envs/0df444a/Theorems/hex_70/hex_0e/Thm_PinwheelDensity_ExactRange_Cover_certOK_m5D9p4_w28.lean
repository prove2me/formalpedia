-- Prove2me | Theorems.hex_70.hex_0e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p4_w28
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w28
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:08:33.484136+00:00
-- url     : https://prove2.me/theorems/700e7910-a2a8-5d74-a8b2-b0fff07f7a12
-- title:
--   Certificate check: words of m5D9p4, group 28
-- statement:
--   Every cyclic word stored in group 28 of the certificate data for the covering m5D9p4 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p4.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_90.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w28

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p4_w28 :
    btOK certM5D9p4W28 = true := by sorry

end PinwheelDensity.ExactRange.Cover
