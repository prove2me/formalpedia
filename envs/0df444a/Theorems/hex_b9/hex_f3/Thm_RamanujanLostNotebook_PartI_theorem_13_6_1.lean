-- Prove2me | Theorems.hex_b9.hex_f3.Thm_RamanujanLostNotebook_PartI_theorem_13_6_1
-- name    : RamanujanLostNotebook.PartI.theorem_13_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:27.672699+00:00
-- url     : https://prove2.me/theorems/b9f3c275-9472-48d5-b815-d841f554334e
-- title:
--   Sharper K-infinity zero bracket
-- statement:
--   For 0<q<1/4 and N≥1, the selected K-infinity zero lies between -q^(-2N) and -q^(1-2N).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.6.1, p. 295, eq. (13.6.2).

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem theorem_13_6_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (N : ℕ) (hN : 0 < N) :
    -(q ^ (2 * N))⁻¹ < ch13KInfRoot q N ∧
    ch13KInfRoot q N < -(q ^ (2 * N - 1))⁻¹ ∧
    ch13KInf (q : ℂ) (ch13KInfRoot q N : ℂ) = 0 := by sorry
end RamanujanLostNotebook.PartI
