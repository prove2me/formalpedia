-- Prove2me | Theorems.hex_93.hex_67.Thm_RamanujanLostNotebook_PartI_corollary_4_2_1_g
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_1_g
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:01:54.06235+00:00
-- url     : https://prove2.me/theorems/9367e0d1-904e-4d55-9c02-435eeb057e53
-- title:
--   Sign of v coefficients in residue 3
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n, v_{5n+3} is negative. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.17).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_1_g (n : ℕ) :
    ch04V (5 * n + 3) < 0 := by sorry
end RamanujanLostNotebook.PartI
