-- Prove2me | Theorems.hex_6c.hex_79.Thm_RamanujanLostNotebook_PartII_entry_4_2_12
-- name    : RamanujanLostNotebook.PartII.entry_4_2_12
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:25.027469+00:00
-- url     : https://prove2.me/theorems/6c792d9e-79d4-4f7b-9fac-6eae5b1a7fbf
-- title:
--   Signed general theta quotient
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPhi(z)=∑_{j∈ℤ}z^{j²}; ramanujanTheta(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j-1)/2}. The series over n≥0 with summand qPoch (-q) q n * q ^ (n ^ 2 + n) / (qPoch q q n * qPoch q (q ^ 2) (n + 1)) converges absolutely with sum ramanujanTheta (-q) (-(q ^ 5)) / thetaPhi (-q). The denominator thetaPhi (-q) is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.12, p. 87.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_12 (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      qPoch (-q) q n * q ^ (n ^ 2 + n) / (qPoch q q n * qPoch q (q ^ 2) (n + 1)))
      (ramanujanTheta (-q) (-(q ^ 5)) / thetaPhi (-q)) := by sorry
end RamanujanLostNotebook.PartII
