-- Prove2me | Theorems.hex_d6.hex_ca.Thm_RamanujanLostNotebook_PartII_entry_1_5_2
-- name    : RamanujanLostNotebook.PartII.entry_1_5_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:37.42961+00:00
-- url     : https://prove2.me/theorems/d6cadb90-8f6a-402e-a148-b268f532af03
-- title:
--   Quartic and quadratic series transformation
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `1 - a q^{2j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.5.2 (printed p. 23 / PDF p. 34; lost notebook p. 42): for every complex `a` and `‖q‖ < 1`, `∑ a^{2n} q^{4n^2}/(q^4;q^4)_n = (aq;q^2)_∞ ∑ a^n q^{n^2}/((q^2;q^2)_n (aq;q^2)_n)`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `1 - a q^{2j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.2, p. 23, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_5_2 (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) ∧
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n)) ∧
    (∑' n : ℕ, a ^ (2 * n) * q ^ (4 * n ^ 2) / qPoch (q ^ 4) (q ^ 4) n) =
      qPochInf (a * q) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (a * q) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
