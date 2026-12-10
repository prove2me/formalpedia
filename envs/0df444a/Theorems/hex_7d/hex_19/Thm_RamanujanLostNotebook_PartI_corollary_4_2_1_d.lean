-- Prove2me | Theorems.hex_7d.hex_19.Thm_RamanujanLostNotebook_PartI_corollary_4_2_1_d
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_1_d
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:15.744989+00:00
-- url     : https://prove2.me/theorems/7d195723-65b1-48ea-a75c-aad75dd5120c
-- title:
--   Sign of v coefficients in residue 0
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n, v_{5n+0} is positive. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.14).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_1_d (n : ℕ) :
    0 < ch04V (5 * n + 0) := by sorry
end RamanujanLostNotebook.PartI
