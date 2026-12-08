-- Prove2me | Theorems.hex_9d.hex_d1.Thm_RamanujanLostNotebook_PartI_corollary_4_2_1_e
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_1_e
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:01:57.858979+00:00
-- url     : https://prove2.me/theorems/9dd1c517-ab73-4927-a528-faefa0d9477d
-- title:
--   Sign of v coefficients in residue 1
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n, v_{5n+1} is positive. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.15).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_1_e (n : ℕ) :
    0 < ch04V (5 * n + 1) := by sorry
end RamanujanLostNotebook.PartI
