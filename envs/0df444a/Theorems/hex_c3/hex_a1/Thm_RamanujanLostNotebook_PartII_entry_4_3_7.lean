-- Prove2me | Theorems.hex_c3.hex_a1.Thm_RamanujanLostNotebook_PartII_entry_4_3_7
-- name    : RamanujanLostNotebook.PartII.entry_4_3_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:59.673963+00:00
-- url     : https://prove2.me/theorems/c3a174b0-ecf8-4302-ad66-fa40acaf0850
-- title:
--   Cleared editorial Bailey interpretation
-- statement:
--   For all complex a, b, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k); ch04ScaledPoch(b,x,r,n)=∏_{k=0}^{n-1}(b-xr^k). Let L_n=(-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n and R_n=qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * q) q·∑L_n. Differs from the printed source: Our statement multiplies the display by (a²q²;q²)_∞, replaces reciprocal-b blocks by finite polynomial products and splits negative-a and b products into shifted tails, retaining all complex a,b, including b=0. The formula itself is the editors’ consistent reconstruction of an underdetermined notebook pattern, not a uniquely specified manuscript claim.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our statement multiplies the display by (a²q²;q²)_∞, replaces reciprocal-b blocks by finite polynomial products and splits negative-a and b products into shifted tails, retaining all complex a,b, including b=0. The formula itself is the editors’ consistent reconstruction of an underdetermined notebook pattern, not a uniquely specified manuscript claim.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.7, p. 91, eq. (4.3.1).

import Mathlib
import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_7 (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n) ∧
    HasSum (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * q ^ (n * (5 * n + 1) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
