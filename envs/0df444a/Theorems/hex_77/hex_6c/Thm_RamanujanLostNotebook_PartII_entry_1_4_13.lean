-- Prove2me | Theorems.hex_77.hex_6c.Thm_RamanujanLostNotebook_PartII_entry_1_4_13
-- name    : RamanujanLostNotebook.PartII.entry_1_4_13
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:25.808563+00:00
-- url     : https://prove2.me/theorems/776c3e8e-8ded-426a-ac34-f187668089b8
-- title:
--   Even and odd reciprocal-product decomposition
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the factors of `(b q; q)_n` and `(b q; q)_∞` are nonzero; we add this as hypothesis `hb` (`b q^{j+1} ≠ 1` for every `j ≥ 0`). The `a`-products are nonzero because `‖a‖ < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.13 (unnumbered display, printed p. 20, lost notebook p. 11). For `‖q‖ < 1` and `‖a‖ < 1`, `∑_{n ≥ 0} (a q)^n / ((q^2; q^2)_n (b q; q)_n) = 1 / ((a q; q^2)_∞ (b q; q)_∞) ∑_{n ≥ 0} (a q; q^2)_n b^{2n} q^{2n^2+n} / (q; q)_{2n} - 1 / ((a q^2; q^2)_∞ (b q; q)_∞) ∑_{n ≥ 0} (a q^2; q^2)_n b^{2n+1} q^{2n^2+3n+1} / (q; q)_{2n+1}`. All three series are asserted summable.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the factors of `(b q; q)_n` and `(b q; q)_∞` are nonzero; we add this as hypothesis `hb` (`b q^{j+1} ≠ 1` for every `j ≥ 0`). The `a`-products are nonzero because `‖a‖ < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.13, p. 20, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_13 (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => (a * q) ^ n / (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q) (q ^ 2) n * b ^ (2 * n) * q ^ (2 * n ^ 2 + n) / qPoch q q (2 * n)) ∧
    Summable (fun n : ℕ =>
      qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) * q ^ (2 * n ^ 2 + 3 * n + 1) /
        qPoch q q (2 * n + 1)) ∧
    (∑' n : ℕ, (a * q) ^ n / (qPoch (q ^ 2) (q ^ 2) n * qPoch (b * q) q n)) =
      1 / (qPochInf (a * q) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, qPoch (a * q) (q ^ 2) n * b ^ (2 * n) * q ^ (2 * n ^ 2 + n) /
            qPoch q q (2 * n)) -
        1 / (qPochInf (a * q ^ 2) (q ^ 2) * qPochInf (b * q) q) *
          (∑' n : ℕ, qPoch (a * q ^ 2) (q ^ 2) n * b ^ (2 * n + 1) * q ^ (2 * n ^ 2 + 3 * n + 1) /
            qPoch q q (2 * n + 1)) := by sorry
end RamanujanLostNotebook.PartII
