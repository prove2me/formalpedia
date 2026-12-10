-- Prove2me | Theorems.hex_c5.hex_f5.Thm_RamanujanLostNotebook_PartI_theorem_13_9_3_complete
-- name    : RamanujanLostNotebook.PartI.theorem_13_9_3_complete
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:47:40.897145+00:00
-- url     : https://prove2.me/theorems/c5f5e192-09de-4008-a72b-20bb1da40f30
-- title:
--   All partial-theta zeros are real and indexed
-- statement:
--   Every complex zero of the partial theta is one of the real zeros selected in the parity intervals.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.

import Mathlib
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

namespace RamanujanLostNotebook.PartI
theorem theorem_13_9_3_complete (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (z : ℂ) :
    ch13Partial (q : ℂ) z = 0 ↔ ∃ i : ℕ, 0 < i ∧ z = (ch13PartialRoot q i : ℂ) := by sorry
end RamanujanLostNotebook.PartI
