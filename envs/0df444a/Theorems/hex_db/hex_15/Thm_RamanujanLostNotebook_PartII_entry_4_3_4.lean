-- Prove2me | Theorems.hex_db.hex_15.Thm_RamanujanLostNotebook_PartII_entry_4_3_4
-- name    : RamanujanLostNotebook.PartII.entry_4_3_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:43:12.392296+00:00
-- url     : https://prove2.me/theorems/db15ca2d-77ad-49f3-b84d-f71d1ce73a35
-- title:
--   Partial-theta Bailey identity
-- statement:
--   For all complex a, q with |q|<1, assuming ‖a * q‖ < 1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k). Let L_n=qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n * a ^ n * q ^ n / qPoch (-a * q) q (2 * n + 1) and R_n=(-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)). The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum 1·∑L_n.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.4, p. 90.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_4 (a q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ‖a * q‖ < 1) :
    Summable (fun n : ℕ =>
      qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n * a ^ n * q ^ n / qPoch (-a * q) q (2 * n + 1)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)))
      ((∑' n : ℕ,
        qPoch q (q ^ 2) n * qPoch (a * q) (q ^ 2) n * a ^ n * q ^ n / qPoch (-a * q) q (2 * n + 1))) := by sorry
end RamanujanLostNotebook.PartII
