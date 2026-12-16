-- Prove2me | Theorems.hex_8e.hex_8d.Thm_RamanujanLostNotebook_PartII_entry_4_3_9
-- name    : RamanujanLostNotebook.PartII.entry_4_3_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:37.961339+00:00
-- url     : https://prove2.me/theorems/8e8d38e0-8b4c-4303-a5e4-e9dd28506450
-- title:
--   Corrected Rogers-Sills transformation
-- statement:
--   For all complex a, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k). Let L_n=a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n and R_n=(-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * (1 - a ^ 2 * q ^ (8 * n + 2)) * a ^ (3 * n) * q ^ (7 * n ^ 2) / qPoch (q ^ 2) (q ^ 2) n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * q) (q ^ 2)·∑L_n. Differs from the printed source: Our correction replaces the printed left denominator (aq;q²)_n by (aq²;q²)_n, matching S₂(a/q;q) on pp.95–96. We split (aq;q)_∞ into its odd product and even shifted tails to retain every complex a. The printed and corrected complete sums disagree at a=q=1/2; this correction is our reconciliation with the book’s proof, not a cited published erratum.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our correction replaces the printed left denominator (aq;q²)_n by (aq²;q²)_n, matching S₂(a/q;q) on pp.95–96. We split (aq;q)_∞ into its odd product and even shifted tails to retain every complex a. The printed and corrected complete sums disagree at a=q=1/2; this correction is our reconciliation with the book’s proof, not a cited published erratum.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.9, p. 94.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_9 (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * (1 - a ^ 2 * q ^ (8 * n + 2)) * a ^ (3 * n) * q ^ (7 * n ^ 2) / qPoch (q ^ 2) (q ^ 2) n)
      ((qPochInf (a * q) (q ^ 2)) * (∑' n : ℕ,
        a ^ n * q ^ (n ^ 2) * qPochInf (a * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)) := by sorry
end RamanujanLostNotebook.PartII
