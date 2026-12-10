-- Prove2me | Theorems.hex_d3.hex_6d.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_h
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_2_h
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:28.798465+00:00
-- url     : https://prove2.me/theorems/d36d60d1-71f2-4a17-aa06-12aca40431bf
-- title:
--   Sign of u coefficients in residue 3
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For every natural n other than [0, 1, 2, 4], u_{5n+3} is negative. The excluded indices are exactly the zero exceptions stated before the printed inequalities.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.34).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_2_h (n : ℕ) (hne0 : n ≠ 0) (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne4 : n ≠ 4) :
    ch04U (5 * n + 3) < 0 := by sorry
end RamanujanLostNotebook.PartI
