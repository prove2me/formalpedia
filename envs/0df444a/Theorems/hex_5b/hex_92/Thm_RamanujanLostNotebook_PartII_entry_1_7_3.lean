-- Prove2me | Theorems.hex_5b.hex_92.Thm_RamanujanLostNotebook_PartII_entry_1_7_3
-- name    : RamanujanLostNotebook.PartII.entry_1_7_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:23.621986+00:00
-- url     : https://prove2.me/theorems/5b9272b4-b0ed-4ed4-a7ab-426b6ca21d79
-- title:
--   Quadratic parameter and base-change transformation
-- statement:
--   Differs from the printed source: the printed statement says "any complex numbers a and c" but divides by `a` (in `c/a`), by `c` (in `a^2 q/c`), by `(aq; q)_n`, `(aq; q)_∞` and `(cq; q^2)_n`; we add `ha0 : a ≠ 0`, `hc0 : c ≠ 0`, `ha : ∀ j, a q^{j+1} ≠ 1` and `hc : ∀ j, c q^{2j+1} ≠ 1`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.7.3 (printed p. 30, lost notebook p. 30). For `‖q‖ < 1` and complex `a`, `c`, `Σ_{n≥0} (c/a; q)_n a^n q^{n(n+1)/2} / ((q; q)_n (aq; q)_n) = (cq; q^2)_∞ / (aq; q)_∞ · Σ_{n≥0} (-1)^n (a^2 q/c; q^2)_n c^n q^{n^2+n} / ((q^2; q^2)_n (cq; q^2)_n)`. Both series converge for all such `a`, `c` (quadratic exponent of `q`); summability is part of the conclusion.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement says "any complex numbers a and c" but divides by `a` (in `c/a`), by `c` (in `a^2 q/c`), by `(aq; q)_n`, `(aq; q)_∞` and `(cq; q^2)_n`; we add `ha0 : a ≠ 0`, `hc0 : c ≠ 0`, `ha : ∀ j, a q^{j+1} ≠ 1` and `hc : ∀ j, c q^{2j+1} ≠ 1`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.3, p. 30, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_3 (a c q : ℂ) (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (hc0 : c ≠ 0)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ 1) (hc : ∀ j : ℕ, c * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (a * q) q n)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n)) ∧
    (∑' n : ℕ, qPoch (c / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q) q n)) =
      qPochInf (c * q) (q ^ 2) / qPochInf (a * q) q *
        (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (c * q) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
