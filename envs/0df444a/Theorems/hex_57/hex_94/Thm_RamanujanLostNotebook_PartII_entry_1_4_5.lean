-- Prove2me | Theorems.hex_57.hex_94.Thm_RamanujanLostNotebook_PartII_entry_1_4_5
-- name    : RamanujanLostNotebook.PartII.entry_1_4_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:13.644214+00:00
-- url     : https://prove2.me/theorems/5794b27d-da33-4e3b-8c0f-de44fcec26f3
-- title:
--   Corrected product-pair summation
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `(-a q; q)_{2n+1}` do not vanish; we add this as hypothesis `ha` (`a q^{j+1} ≠ -1` for all `j ≥ 0`). The formula correction is Andrews–Berndt’s; our exclusions or equivalent indexing are separate. The original manuscript version is not asserted. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.5 (as corrected by Andrews and Berndt), printed p. 15 / PDF p. 26; lost notebook p. 15. For `|q| < 1` and complex `a`: `∑_{n ≥ 0} (-a q; q)_n (-q; q)_n q^n = (-q; q)_∞ (-a q; q)_∞ ∑_{n ≥ 0} (q; q^2)_n q^{2n} / (-a q; q)_{2n+1}`, both series converging. The book marks the entry as a corrected version of Ramanujan's claim but does not display the original, so only the editors' version is stated.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `(-a q; q)_{2n+1}` do not vanish; we add this as hypothesis `ha` (`a q^{j+1} ≠ -1` for all `j ≥ 0`). The formula correction is Andrews–Berndt’s; our exclusions or equivalent indexing are separate. The original manuscript version is not asserted. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.5, p. 15, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_5 (a q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n) ∧
      Summable (fun n : ℕ => qPoch q (q ^ 2) n * q ^ (2 * n) / qPoch (-(a * q)) q (2 * n + 1)) ∧
      (∑' n : ℕ, qPoch (-(a * q)) q n * qPoch (-q) q n * q ^ n) =
        qPochInf (-q) q * qPochInf (-(a * q)) q *
          (∑' n : ℕ, qPoch q (q ^ 2) n * q ^ (2 * n) / qPoch (-(a * q)) q (2 * n + 1)) := by sorry
end RamanujanLostNotebook.PartII
