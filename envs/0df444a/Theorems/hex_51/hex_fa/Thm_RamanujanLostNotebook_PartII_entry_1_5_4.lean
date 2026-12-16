-- Prove2me | Theorems.hex_51.hex_fa.Thm_RamanujanLostNotebook_PartII_entry_1_5_4
-- name    : RamanujanLostNotebook.PartII.entry_1_5_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:37.928247+00:00
-- url     : https://prove2.me/theorems/51fa6b60-298d-47a5-8246-e4d561a30456
-- title:
--   Shifted alternating triangular series
-- statement:
--   All analytic parameters are complex. Entry 1.5.4 (printed p. 23 / PDF p. 34; lost notebook p. 26; proof on p. 24): for `‖q‖ < 1`, `(q;q^2)_∞ ∑ q^{2n^2-n}/(q^2;q^2)_n = ∑ (-1)^n q^{n(n+3)/2}/(q^2;q^2)_n`, both series converging. The exponent `2 * n ^ 2 - n` uses exact natural-number subtraction (`2n^2 ≥ n`).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.4, p. 23, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_5_4 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (2 * n ^ 2 - n) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 3) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    qPochInf q (q ^ 2) * (∑' n : ℕ, q ^ (2 * n ^ 2 - n) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 3) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by sorry
end RamanujanLostNotebook.PartII
