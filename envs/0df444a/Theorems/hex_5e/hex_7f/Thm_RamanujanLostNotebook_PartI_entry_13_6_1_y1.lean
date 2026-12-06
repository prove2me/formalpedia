-- Prove2me | Theorems.hex_5e.hex_7f.Thm_RamanujanLostNotebook_PartI_entry_13_6_1_y1
-- name    : RamanujanLostNotebook.PartI.entry_13_6_1_y1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:24.414505+00:00
-- url     : https://prove2.me/theorems/5e7f6f3a-121c-4010-8b26-f4c4be8fecf0
-- title:
--   Explicit recursive coefficient y1
-- statement:
--   For real 0<q<1/4, let y_i be the uniquely determined family solving (13.5.1), explicitly encoded by the partition recursion in this file, and ψ(q)=∑_(n≥0)q^(n(n+1)/2). Then y_1=1/((1-q)ψ(q)²).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.2).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_13_6_1_y1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    thetaPsi (q : ℂ) ≠ 0 ∧
    ch13Y (q : ℂ) 1 = 1 / ((1 - (q : ℂ)) * thetaPsi (q : ℂ) ^ 2) := by sorry
end RamanujanLostNotebook.PartI
