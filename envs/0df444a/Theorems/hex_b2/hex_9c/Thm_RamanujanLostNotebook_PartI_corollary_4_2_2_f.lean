-- Prove2me | Theorems.hex_b2.hex_9c.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_f
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_2_f
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:57.448663+00:00
-- url     : https://prove2.me/theorems/b29c0a4b-8ee9-4944-9f60-de5a4ce5ab57
-- title:
--   Sign of u coefficients in residue 1
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n, u_{5n+1} is negative. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.32).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_2_f (n : ℕ) :
    ch04U (5 * n + 1) < 0 := by sorry
end RamanujanLostNotebook.PartI
