-- Prove2me | Theorems.hex_c9.hex_5f.Thm_RamanujanLostNotebook_PartII_entry_4_2_15
-- name    : RamanujanLostNotebook.PartII.entry_4_2_15
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:46.514192+00:00
-- url     : https://prove2.me/theorems/c95fb596-8d95-41c1-b6bf-7058e71c5e87
-- title:
--   Gollnitz-Gordon specialization
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPsi(z)=∑_{j≥0}z^{j(j+1)/2}; ramanujanTheta(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j-1)/2}. The series over n≥0 with summand (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n converges absolutely with sum thetaPsi (q ^ 4) / ramanujanTheta q (q ^ 7). The denominator ramanujanTheta q (q ^ 7) is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.15, p. 88.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_15 (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 7) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      (thetaPsi (q ^ 4) / ramanujanTheta q (q ^ 7)) := by sorry
end RamanujanLostNotebook.PartII
