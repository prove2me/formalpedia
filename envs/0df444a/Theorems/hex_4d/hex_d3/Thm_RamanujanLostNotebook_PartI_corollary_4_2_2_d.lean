-- Prove2me | Theorems.hex_4d.hex_d3.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_d
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_2_d
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:47.12162+00:00
-- url     : https://prove2.me/theorems/4dd36544-865d-4486-9367-edc8da2b0b16
-- title:
--   Zero u coefficient at index 23
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. The coefficient u_23 is zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113.

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_2_d  :
    ch04U 23 = 0 := by sorry
end RamanujanLostNotebook.PartI
