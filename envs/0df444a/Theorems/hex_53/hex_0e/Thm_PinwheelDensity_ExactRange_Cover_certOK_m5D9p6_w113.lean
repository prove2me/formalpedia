-- Prove2me | Theorems.hex_53.hex_0e.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p6_w113
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w113
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:25:28.954163+00:00
-- url     : https://prove2.me/theorems/530e8aaf-24e1-5da5-9770-4f9036471e3d
-- title:
--   Certificate check: words of m5D9p6, group 113
-- statement:
--   Every cyclic word stored in group 113 of the certificate data for the covering m5D9p6 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p6.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_96.hex_47.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w113

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p6_w113 :
    btOK certM5D9p6W113 = true := by sorry

end PinwheelDensity.ExactRange.Cover
