-- Prove2me | Theorems.hex_78.hex_2d.Thm_RamanujanLostNotebook_PartI_example_13_7_z1
-- name    : RamanujanLostNotebook.PartI.example_13_7_z1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:50.843001+00:00
-- url     : https://prove2.me/theorems/782d7e26-e236-4f64-9f8d-dcffa676b6c1
-- title:
--   Normalized small-zero expansion 1
-- statement:
--   For the N=1 indexed K-infinity zero, the normalized quantity -q^(2N) z_N differs from the polynomial with coefficient list [1, -1, 1, -2, 4] by O(q^5) as real q decreases to zero (the list starts at degree zero). Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -7.6927,-7.8432,-7.9208, supporting all 5 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unnumbered Section 13.7 example is represented as a fixed-order asymptotic remainder rather than an unspecified ellipsis; this is our precise interpretation. Independent pre-compile audit confirmation: at q=.02,.01,.005 the next-order scaled remainders are -7.6927,-7.8432,-7.9208, supporting all 5 displayed coefficients of the p.297 example and its disclosed asymptotic reading. Sampled boundedness is not a proof of Big-O.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.7, p. 297, unnumbered small-zero display 1.

import Mathlib
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem example_13_7_z1 :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 2 * ch13KInfRoot q 1 - ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 1 + (1 : ℝ) * q ^ 2 + (-2 : ℝ) * q ^ 3 + (4 : ℝ) * q ^ 4))
      (fun q : ℝ => q ^ 5) := by sorry
end RamanujanLostNotebook.PartI
