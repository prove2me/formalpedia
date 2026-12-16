-- Prove2me | Theorems.hex_d9.hex_73.Thm_RamanujanLostNotebook_PartII_entry_1_6_7
-- name    : RamanujanLostNotebook.PartII.entry_1_6_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:47.505571+00:00
-- url     : https://prove2.me/theorems/d9739a02-7ad4-470c-8e30-18de57b38767
-- title:
--   Euler product and quadratic bivariate series
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `1 - b q^{j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `hb`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.6.7 (printed p. 27 / PDF p. 38; lost notebook p. 40): for `‖a‖ < 1`, complex `b` and `‖q‖ < 1`, `(a;q)_∞ ∑ a^n/((q;q)_n (bq;q)_n) = ∑ a^n b^n q^{n^2}/((q;q)_n (bq;q)_n)`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `1 - b q^{j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `hb`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.7, p. 27, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_6_7 (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => a ^ n / (qPoch q q n * qPoch (b * q) q n)) ∧
    Summable (fun n : ℕ => a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (b * q) q n)) ∧
    qPochInf a q * (∑' n : ℕ, a ^ n / (qPoch q q n * qPoch (b * q) q n)) =
      (∑' n : ℕ, a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch q q n * qPoch (b * q) q n)) := by sorry
end RamanujanLostNotebook.PartII
