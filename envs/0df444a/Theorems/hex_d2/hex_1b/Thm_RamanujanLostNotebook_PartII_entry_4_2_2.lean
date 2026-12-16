-- Prove2me | Theorems.hex_d2.hex_1b.Thm_RamanujanLostNotebook_PartII_entry_4_2_2
-- name    : RamanujanLostNotebook.PartII.entry_4_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:36.46648+00:00
-- url     : https://prove2.me/theorems/d21b10f2-783f-4854-8b77-aa29c79a0be0
-- title:
--   Shifted Rogers parameter identity
-- statement:
--   For all complex a, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k). Let L_n=a ^ n * q ^ (n ^ 2 + n) / qPoch q q n and R_n=(-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a * q ^ (2 * n + 1)) * a ^ (2 * n) * q ^ (n * (5 * n + 3) / 2) / qPoch q q n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * q) q·∑L_n.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.2, p. 83.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_2 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2 + n) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) q n * (1 - a * q ^ (2 * n + 1)) * a ^ (2 * n) * q ^ (n * (5 * n + 3) / 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        a ^ n * q ^ (n ^ 2 + n) / qPoch q q n)) := by sorry
end RamanujanLostNotebook.PartII
