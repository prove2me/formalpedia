-- Prove2me | Theorems.hex_a6.hex_b0.Thm_RamanujanLostNotebook_PartII_entry_1_5_1_b
-- name    : RamanujanLostNotebook.PartII.entry_1_5_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:55.66741+00:00
-- url     : https://prove2.me/theorems/a6b0e980-7ac2-42cf-8299-040fdcf0150b
-- title:
--   Gaussian series with two product expansions — second equality
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{2j+2}` and `1 + a q^{2j+1}` (j ≥ 0) are nonzero; we add these as hypotheses `hB` and `hC`. The printed chain is one label; this is its second component. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.5.1, second equality (printed p. 23 / PDF p. 34; lost notebook p. 42): for every complex `a` and `‖q‖ < 1`, `(-aq^2;q^2)_∞ ∑ a^n q^{n^2}/((q^2;q^2)_n (-aq^2;q^2)_n) = (-aq;q^2)_∞ ∑ a^n q^{n^2+n}/((q^2;q^2)_n (-aq;q^2)_n)`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{2j+2}` and `1 + a q^{2j+1}` (j ≥ 0) are nonzero; we add these as hypotheses `hB` and `hC`. The printed chain is one label; this is its second component. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.5.1, p. 23, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_5_1_b (a q : ℂ) (hq : ‖q‖ < 1)
    (hB : ∀ j : ℕ, a * q ^ (2 * j + 2) ≠ -1)
    (hC : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ -1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) ∧
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n)) ∧
    qPochInf (-(a * q ^ 2)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q ^ 2)) (q ^ 2) n)) =
      qPochInf (-(a * q)) (q ^ 2) *
        (∑' n : ℕ, a ^ n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(a * q)) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
