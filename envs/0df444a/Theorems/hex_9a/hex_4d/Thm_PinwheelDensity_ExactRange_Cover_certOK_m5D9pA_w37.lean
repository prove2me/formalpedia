-- Prove2me | Theorems.hex_9a.hex_4d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9pA_w37
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w37
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:29:24.642996+00:00
-- url     : https://prove2.me/theorems/9a4d8872-0628-581e-8cca-1c837ef74037
-- title:
--   Certificate check: words of m5D9pA, group 37
-- statement:
--   Every cyclic word stored in group 37 of the certificate data for the covering m5D9pA dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9pA.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0f.hex_92.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w37

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9pA_w37 :
    btOK certM5D9pAW37 = true := by sorry

end PinwheelDensity.ExactRange.Cover
