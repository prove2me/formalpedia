-- Prove2me | Theorems.hex_d2.hex_46.Thm_RamanujanLostNotebook_PartII_entry_1_4_10
-- name    : RamanujanLostNotebook.PartII.entry_1_4_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:25.558553+00:00
-- url     : https://prove2.me/theorems/d2461393-9a8f-41a1-908e-f52c29e08925
-- title:
--   Reciprocal Euler product and partial theta
-- statement:
--   All analytic parameters are complex. Entry 1.4.10 ((1.4.18), printed p. 19, lost notebook p. 10). For `‖q‖ < 1`, `∑_{n ≥ 0} q^n / (q; q)_n^2 = (1 / (q; q)_∞^2) ∑_{n ≥ 0} (-1)^n q^{n(n+1)/2}`. The right series is a false theta series; both series are asserted summable. All denominators are nonzero for `‖q‖ < 1`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.10, p. 19, eq. (1.4.18).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_10 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ n / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) ∧
    (∑' n : ℕ, q ^ n / qPoch q q n ^ 2) =
      1 / qPochInf q q ^ 2 * (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) := by sorry
end RamanujanLostNotebook.PartII
