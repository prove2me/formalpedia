-- Prove2me | Theorems.hex_7d.hex_7e.Thm_RamanujanLostNotebook_PartII_entry_1_6_2
-- name    : RamanujanLostNotebook.PartII.entry_1_6_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:43.521041+00:00
-- url     : https://prove2.me/theorems/7d7ebde4-4887-4419-83c7-87ac119058ff
-- title:
--   Partial-theta series with an even-base denominator
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{2j+2}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.6.2 (printed p. 25 / PDF p. 36; lost notebook p. 28): for every complex `a` and `‖q‖ < 1`, `∑_{n≥0} a^n q^{n^2} = 1 + ∑_{n≥1} (-q;q)_{n-1} a^n q^{n(n+1)/2}/(-aq^2;q^2)_n`, both series converging; the right series is written with index `n + 1`, `n ≥ 0`.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{2j+2}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.2, p. 25, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_6_2 (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 2) ≠ -1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n ^ 2)) ∧
    Summable (fun n : ℕ => qPoch (-q) q n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1)) ∧
    (∑' n : ℕ, a ^ n * q ^ (n ^ 2)) =
      1 + (∑' n : ℕ, qPoch (-q) q n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        qPoch (-(a * q ^ 2)) (q ^ 2) (n + 1)) := by sorry
end RamanujanLostNotebook.PartII
