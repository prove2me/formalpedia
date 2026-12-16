-- Prove2me | Theorems.hex_a4.hex_2c.Thm_RamanujanLostNotebook_PartII_entry_4_3_1
-- name    : RamanujanLostNotebook.PartII.entry_4_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:50.595101+00:00
-- url     : https://prove2.me/theorems/a42c8dbf-181c-4a4d-bb26-e60910897aff
-- title:
--   First Bailey specialization
-- statement:
--   For all complex a, b, q with |q|<1, assuming ∀ k : ℕ, 1 - a * q ^ (2 * k + 2) ≠ 0. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k); ch04ScaledPoch(b,x,r,n)=∏_{k=0}^{n-1}(b-xr^k). Let L_n=ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n) and R_n=(-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * ch04ScaledPoch b (-a * q) q (2 * n) * (1 - a * q ^ (4 * n + 1)) * a ^ n * q ^ (5 * n ^ 2 + n) * qPochInf (-b * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * q) q·∑L_n. Differs from the printed source: Our statement clears (aq;q)_∞, replaces reciprocal-b blocks by polynomial products and combines (-bq;q)_∞ with its finite prefixes into tails; b=0 and removable odd-a and b singularities are retained. Only genuine (aq²;q²)_n poles are excluded.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our statement clears (aq;q)_∞, replaces reciprocal-b blocks by polynomial products and combines (-bq;q)_∞ with its finite prefixes into tails; b=0 and removable odd-a and b singularities are retained. Only genuine (aq²;q²)_n poles are excluded.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.1, p. 89.

import Mathlib
import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_1 (a b q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ∀ k : ℕ, 1 - a * q ^ (2 * k + 2) ≠ 0) :
    Summable (fun n : ℕ =>
      ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * ch04ScaledPoch b (-a * q) q (2 * n) * (1 - a * q ^ (4 * n + 1)) * a ^ n * q ^ (5 * n ^ 2 + n) * qPochInf (-b * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n))) := by sorry
end RamanujanLostNotebook.PartII
