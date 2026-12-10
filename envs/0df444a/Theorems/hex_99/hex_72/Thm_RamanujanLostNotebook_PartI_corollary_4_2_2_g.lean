-- Prove2me | Theorems.hex_99.hex_72.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_g
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_2_g
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:08.484983+00:00
-- url     : https://prove2.me/theorems/99725b68-8369-4e94-bb5c-935d384187cc
-- title:
--   Sign of u coefficients in residue 2
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n, u_{5n+2} is positive. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.33).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_2_g (n : ℕ) :
    0 < ch04U (5 * n + 2) := by sorry
end RamanujanLostNotebook.PartI
