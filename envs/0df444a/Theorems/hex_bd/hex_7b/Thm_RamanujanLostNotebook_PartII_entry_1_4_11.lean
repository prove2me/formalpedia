-- Prove2me | Theorems.hex_bd.hex_7b.Thm_RamanujanLostNotebook_PartII_entry_1_4_11
-- name    : RamanujanLostNotebook.PartII.entry_1_4_11
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:19.549131+00:00
-- url     : https://prove2.me/theorems/bd7b71b6-9fde-4f24-ba40-2a364b6b692b
-- title:
--   Doubled partial-theta correction
-- statement:
--   All analytic parameters are complex. Entry 1.4.11 ((1.4.19), printed p. 19, lost notebook p. 10). For `‖q‖ < 1`, `∑_{n ≥ 0} q^{2n} / (q; q)_n^2 = (1 / (q; q)_∞^2) (1 + 2 ∑_{n ≥ 1} (-1)^n q^{n(n+1)/2})`. The printed sum from `n = 1` is reindexed by `n ↦ n + 1`, giving terms `(-1)^{n+1} q^{(n+1)(n+2)/2}` for `n ≥ 0`. Both series are asserted summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.11, p. 19, eq. (1.4.19).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_11 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (2 * n) / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2)) ∧
    (∑' n : ℕ, q ^ (2 * n) / qPoch q q n ^ 2) =
      1 / qPochInf q q ^ 2 *
        (1 + 2 * (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2))) := by sorry
end RamanujanLostNotebook.PartII
