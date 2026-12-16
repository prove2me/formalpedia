-- Prove2me | Theorems.hex_c2.hex_10.Thm_RamanujanLostNotebook_PartII_entry_4_2_5
-- name    : RamanujanLostNotebook.PartII.entry_4_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:43:12.37224+00:00
-- url     : https://prove2.me/theorems/c21028ab-99d0-47d2-bad2-e2b0754dee5a
-- title:
--   Corrected lambda transformation
-- statement:
--   For all complex a, l, q with |q|<1, assuming ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k); ch04ScaledPoch(b,x,r,n)=∏_{k=0}^{n-1}(b-xr^k). Let L_n=l ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n) and R_n=ch04ScaledPoch a l q (n + 1) * qPoch (l * q) q ((n + 1) - 1) * (1 - l * q ^ (2 * (n + 1))) * l ^ (n + 1) * q ^ (2 * (n + 1) ^ 2) / (qPoch q q (n + 1) * qPoch (a * q) q (n + 1)). The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (l * q) q·∑L_n - 1. Differs from the printed source: Our correction starts the tail at printed n=1, retaining the isolated 1: the printed n=0 tail term is also 1 and would give 1=2 at (a,λ,q)=(1,0,0). We use ∏_{k<n}(a-λq^k) for (λ/a;q)_n a^n, retaining a=0 and λ=1, and exclude genuine (aq;q)_n poles. This is our reconciliation, not a cited published erratum.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our correction starts the tail at printed n=1, retaining the isolated 1: the printed n=0 tail term is also 1 and would give 1=2 at (a,λ,q)=(1,0,0). We use ∏_{k<n}(a-λq^k) for (λ/a;q)_n a^n, retaining a=0 and λ=1, and exclude genuine (aq;q)_n poles. This is our reconciliation, not a cited published erratum.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.5, p. 84.

import Mathlib
import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_5 (a l q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) :
    Summable (fun n : ℕ =>
      l ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) ∧
    HasSum (fun n : ℕ =>
      ch04ScaledPoch a l q (n + 1) * qPoch (l * q) q ((n + 1) - 1) * (1 - l * q ^ (2 * (n + 1))) * l ^ (n + 1) * q ^ (2 * (n + 1) ^ 2) / (qPoch q q (n + 1) * qPoch (a * q) q (n + 1)))
      ((qPochInf (l * q) q) * (∑' n : ℕ,
        l ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (a * q) q n)) + (-1)) := by sorry
end RamanujanLostNotebook.PartII
