-- Prove2me | Theorems.hex_ab.hex_50.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p6_w117
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w117
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:29.004928+00:00
-- url     : https://prove2.me/theorems/ab50a22e-7505-5a38-8b4d-0dff16c0ba8a
-- title:
--   Certificate check: words of m5D9p6, group 117
-- statement:
--   Every cyclic word stored in group 117 of the certificate data for the covering m5D9p6 dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p6.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_fa.hex_93.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w117

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p6_w117 :
    btOK certM5D9p6W117 = true := by sorry

end PinwheelDensity.ExactRange.Cover
