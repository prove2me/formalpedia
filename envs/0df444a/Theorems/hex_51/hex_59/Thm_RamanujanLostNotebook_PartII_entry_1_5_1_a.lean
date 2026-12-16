-- Prove2me | Theorems.hex_51.hex_59.Thm_RamanujanLostNotebook_PartII_entry_1_5_1_a
-- name    : RamanujanLostNotebook.PartII.entry_1_5_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:44.434025+00:00
-- url     : https://prove2.me/theorems/5159fee4-fb55-45ee-9137-00496b87b825
-- title:
--   Gaussian series with two product expansions — first equality
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{2j+2}` (j ≥ 0) of the middle expression are nonzero; we add this as hypothesis `hB`. The printed chain is one label; this is its first component. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.5.1, first equality (printed p. 23 / PDF p. 34; lost notebook p. 42): for every complex `a` and `‖q‖ < 1`, `∑ a^n q^{n^2}/(q;q)_n = (-aq^2;q^2)_∞ ∑ a^n q^{n^2}/((q^2;q^2)_n (-aq^2;q^2)_n)`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{2j+2}` (j ≥ 0) of the middle expression are nonzero; we add this as hypothesis `hB`. The printed chain is one label; this is its first component. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.1, p. 23, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_5_1_a (a q : ℂ) (hq : ‖q‖ < 1)
    (hB : ∀ j : ℕ, a * q ^ (2 * j + 2) ≠ -1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) / qPoch q q n) ∧
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) ∧
    (∑' n : ℕ, a ^ n * q ^ (n ^ 2) / qPoch q q n) =
      qPochInf (-(a * q ^ 2)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
