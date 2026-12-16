-- Prove2me | Theorems.hex_7a.hex_42.Thm_RamanujanLostNotebook_PartII_entry_4_3_8
-- name    : RamanujanLostNotebook.PartII.entry_4_3_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:55.694729+00:00
-- url     : https://prove2.me/theorems/7a421eef-9633-473c-859e-d42ba2da6aee
-- title:
--   Cleared negative-product Bailey identity
-- statement:
--   For all complex a, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k). Let L_n=(-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q and R_n=qPoch (-q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) * q ^ (n * (5 * n + 1) / 2) * qPochInf (-a * q ^ (n + 1)) q. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum 1·∑L_n. Differs from the printed source: Our statement multiplies both series by (-aq;q)_∞ and replaces finite quotients by shifted tails. It retains every complex a without assigning quotient values at the printed denominator zeros.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our statement multiplies both series by (-aq;q)_∞ and replaces finite quotients by shifted tails. It retains every complex a without assigning quotient values at the printed denominator zeros.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.8, p. 93, eq. (4.3.4).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_8 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q) ∧
    HasSum (fun n : ℕ =>
      qPoch (-q) q n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ (3 * n) * q ^ (n * (5 * n + 1) / 2) * qPochInf (-a * q ^ (n + 1)) q)
      ((∑' n : ℕ,
        (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q)) := by sorry
end RamanujanLostNotebook.PartII
