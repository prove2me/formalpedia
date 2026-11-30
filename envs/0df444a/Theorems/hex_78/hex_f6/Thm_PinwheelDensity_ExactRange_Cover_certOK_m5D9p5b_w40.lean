-- Prove2me | Theorems.hex_78.hex_f6.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w40
-- name    : PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w40
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:21.615543+00:00
-- url     : https://prove2.me/theorems/78f6e7cb-3864-5efc-92c5-6515639a5cde
-- title:
--   Certificate check: words of m5D9p5b, group 40
-- statement:
--   Every cyclic word stored in group 40 of the certificate data for the covering m5D9p5b dominates its recorded box: for each task $i$ with box bound $b_i$, the gap criterion of Lemma C.1 (paper 387) holds, so the periodic schedule given by the word serves every density vector $d$ with $d_i\le b_i$ (strictly, for strict bounds).
--
--   This is the Boolean check `btOK` evaluated on the stored tree; it is used by all coverage pieces of m5D9p5b.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3 (domination by finite families of periodic schedules); Arisan (paper 387), Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_20.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w40

namespace PinwheelDensity.ExactRange.Cover

theorem certOK_m5D9p5b_w40 :
    btOK certM5D9p5bW40 = true := by sorry

end PinwheelDensity.ExactRange.Cover
