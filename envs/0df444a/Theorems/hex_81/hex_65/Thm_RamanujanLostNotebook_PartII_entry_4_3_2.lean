-- Prove2me | Theorems.hex_81.hex_65.Thm_RamanujanLostNotebook_PartII_entry_4_3_2
-- name    : RamanujanLostNotebook.PartII.entry_4_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:01.182143+00:00
-- url     : https://prove2.me/theorems/81653d08-d1ed-44e4-be46-9337594d37ac
-- title:
--   Single-parameter Bailey specialization
-- statement:
--   For all complex a, q with |q|<1, assuming ∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k). Let L_n=a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q ^ 2) (q ^ 2) n and R_n=qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (3 * n) * q ^ (5 * n ^ 2 + n) / qPoch (-a * q ^ 2) (q ^ 2) n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum 1·∑L_n. Differs from the printed source: We make the finite (-aq²;q²)_n denominator exclusions explicit; the printed arbitrary-a sentence includes a=-4 at q=1/2, where the first such denominator is zero.
--
--   **Discrepancy from the printed source.** Differs from the printed source: We make the finite (-aq²;q²)_n denominator exclusions explicit; the printed arbitrary-a sentence includes a=-4 at q=1/2, where the first such denominator is zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.2, p. 90.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_2 (a q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q ^ 2) (q ^ 2) n) ∧
    HasSum (fun n : ℕ =>
      qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (3 * n) * q ^ (5 * n ^ 2 + n) / qPoch (-a * q ^ 2) (q ^ 2) n)
      ((∑' n : ℕ,
        a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q ^ 2) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
