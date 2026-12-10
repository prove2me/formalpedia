-- Prove2me | Theorems.hex_84.hex_c1.Thm_RamanujanLostNotebook_PartI_corollary_4_2_1_h
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_1_h
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:16.67014+00:00
-- url     : https://prove2.me/theorems/84c16d86-e28d-4aae-8a3c-143baab0e9de
-- title:
--   Sign of v coefficients in residue 4
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n other than [0, 1], v_{5n+4} is negative. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.18).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_1_h (n : ℕ) (hne0 : n ≠ 0) (hne1 : n ≠ 1) :
    ch04V (5 * n + 4) < 0 := by sorry
end RamanujanLostNotebook.PartI
