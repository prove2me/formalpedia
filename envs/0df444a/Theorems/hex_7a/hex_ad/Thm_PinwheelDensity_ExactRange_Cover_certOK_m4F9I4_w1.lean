-- Prove2me | Theorems.hex_7a.hex_ad.Thm_PinwheelDensity_ExactRange_Cover_certOK_m4F9I4_w1
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:56.487987+00:00
-- url     : https://prove2.me/theorems/7aad98cb-68f0-5c1e-af50-77119c1890ac
-- title:
--   Certificate check: words of m4F9I4, group 1
-- statement:
--   Every cyclic word stored in group 1 of the certificate data for the covering m4F9I4 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m4F9I4.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c4.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w1

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m4F9I4_w1 :
    btOK certM4F9I4W1 = true := by sorry

end PinwheelDensity.ExactRange.Cover
