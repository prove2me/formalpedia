-- Prove2me | Theorems.hex_88.hex_58.Thm_RamanujanLostNotebook_PartII_entry_4_2_7
-- name    : RamanujanLostNotebook.PartII.entry_4_2_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:40.042986+00:00
-- url     : https://prove2.me/theorems/8858da76-ea1c-4d2f-a75f-28e4fe6a1916
-- title:
--   Phi over psi series
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPhi(z)=∑_{j∈ℤ}z^{j²}; thetaPsi(z)=∑_{j≥0}z^{j(j+1)/2}. The series over n≥0 with summand (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n converges absolutely with sum thetaPhi (q ^ 3) / thetaPsi q. The denominator thetaPsi q is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.7, p. 85.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_7 (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)
      (thetaPhi (q ^ 3) / thetaPsi q) := by sorry
end RamanujanLostNotebook.PartII
