-- Prove2me | Theorems.hex_cc.hex_6c.Thm_RamanujanLostNotebook_PartI_example_13_7_z5
-- name    : RamanujanLostNotebook.PartI.example_13_7_z5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:40.187168+00:00
-- url     : https://prove2.me/theorems/cc6cd131-c200-4f51-9c6b-ffd8387ab3f7
-- title:
--   Normalized small-zero expansion 5
-- statement:
--   For the N=5 indexed K-infinity zero, the normalized quantity -q^(2N) z_N differs from the polynomial with coefficient list [1, 0, 0, 0, 0, -1, 1, -2, 4, -7, 11, -17, 27, -42, 62, -90, 132, -192, 275, -398, 591, -900, 1417, -2327, 3971] by O(q^25) as real q decreases to zero (the list starts at degree zero). Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Differs from the printed source: the q^9 coefficient in the normalized fifth zero, p.297, is printed +7; we propose -7. Recomputing the normalized zero at q=.02,.01,.005 supports -7 and refutes +7 by a divergent scaled remainder. This correction is ours: numerical evidence, not a proof; the literal +7 version is excluded. Independent pre-compile audit confirmation: at q=.02,.01,.005 the corrected -7q^9 prefix gives scaled residuals -6731.34,-6849.54,-6910.22, whereas printed +7q^9 gives -2.13623e28,-1.4e33,-9.17504e37. The p.297 sign correction is confirmed independently by numerical evidence, not a proof; the corrected statement remains provisional as a theorem stub.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Differs from the printed source: the q^9 coefficient in the normalized fifth zero, p.297, is printed +7; we propose -7. Recomputing the normalized zero at q=.02,.01,.005 supports -7 and refutes +7 by a divergent scaled remainder. This correction is ours: numerical evidence, not a proof; the literal +7 version is excluded. Independent pre-compile audit confirmation: at q=.02,.01,.005 the corrected -7q^9 prefix gives scaled residuals -6731.34,-6849.54,-6910.22, whereas printed +7q^9 gives -2.13623e28,-1.4e33,-9.17504e37. The p.297 sign correction is confirmed independently by numerical evidence, not a proof; the corrected statement remains provisional as a theorem stub.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 5.

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem example_13_7_z5 :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 10 * ch13KInfRoot q 5 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 5 + (1 : ℝ) * q ^ 6 + (-2 : ℝ) * q ^ 7 + (4 : ℝ) * q ^ 8 + (-7 : ℝ) * q ^ 9 + (11 : ℝ) * q ^ 10 + (-17 : ℝ) * q ^ 11 + (27 : ℝ) * q ^ 12 + (-42 : ℝ) * q ^ 13 + (62 : ℝ) * q ^ 14 + (-90 : ℝ) * q ^ 15 + (132 : ℝ) * q ^ 16 + (-192 : ℝ) * q ^ 17 + (275 : ℝ) * q ^ 18 + (-398 : ℝ) * q ^ 19 + (591 : ℝ) * q ^ 20 + (-900 : ℝ) * q ^ 21 + (1417 : ℝ) * q ^ 22 + (-2327 : ℝ) * q ^ 23 + (3971 : ℝ) * q ^ 24))
      (fun q : ℝ => q ^ 25) := by sorry
end RamanujanLostNotebook.PartI
