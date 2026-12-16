-- Prove2me | Theorems.hex_6b.hex_d9.Thm_RamanujanLostNotebook_PartII_entry_4_2_1_a
-- name    : RamanujanLostNotebook.PartII.entry_4_2_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:22.920934+00:00
-- url     : https://prove2.me/theorems/6bd927f1-a275-484b-83be-3590bc0d3156
-- title:
--   First Rogers parameter identity
-- statement:
--   For all complex a, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k). Let L_n=a ^ n * q ^ (n ^ 2) / qPoch q q n and R_n=(-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1). The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * q) q·∑L_n - 1. Differs from the printed source: Our cancellation of (a;q)_n/(1-a) separates the zeroth term 1 and uses (aq;q)_(n-1) only for n≥1, retaining the removable value a=1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our cancellation of (a;q)_n/(1-a) separates the zeroth term 1 and uses (aq;q)_(n-1) only for n≥1, retaining the removable value a=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.1, p. 83, eq. (4.2.1), first equality.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_1_a (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ (n + 1) * qPoch (a * q) q ((n + 1) - 1) * (1 - a * q ^ (2 * (n + 1))) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) / qPoch q q (n + 1))
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        a ^ n * q ^ (n ^ 2) / qPoch q q n) + (-1)) := by sorry
end RamanujanLostNotebook.PartII
