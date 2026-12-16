-- Prove2me | Theorems.hex_cc.hex_ab.Thm_RamanujanLostNotebook_PartII_entry_4_2_9
-- name    : RamanujanLostNotebook.PartII.entry_4_2_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:36.544477+00:00
-- url     : https://prove2.me/theorems/ccab15cf-e465-4bb3-a3c4-da31a041ba2f
-- title:
--   Shifted negative phi quotient
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPhi(z)=∑_{j∈ℤ}z^{j²}. The series over n≥0 with summand qPoch (-q) q n * q ^ (n ^ 2) / (qPoch q q n * qPoch q (q ^ 2) (n + 1)) converges absolutely with sum thetaPhi (-(q ^ 3)) / thetaPhi (-q). The denominator thetaPhi (-q) is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.9, p. 86.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_9 (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      qPoch (-q) q n * q ^ (n ^ 2) / (qPoch q q n * qPoch q (q ^ 2) (n + 1)))
      (thetaPhi (-(q ^ 3)) / thetaPhi (-q)) := by sorry
end RamanujanLostNotebook.PartII
