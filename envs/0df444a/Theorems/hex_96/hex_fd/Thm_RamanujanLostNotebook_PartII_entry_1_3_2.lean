-- Prove2me | Theorems.hex_96.hex_fd.Thm_RamanujanLostNotebook_PartII_entry_1_3_2
-- name    : RamanujanLostNotebook.PartII.entry_1_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:05.1279+00:00
-- url     : https://prove2.me/theorems/96fdfb6f-bf30-4646-9e2a-ef29049e43a5
-- title:
--   Gaussian summation with a parameter quotient
-- statement:
--   Differs from the printed source: the printed term contains the quotient `-b/a`, which is undefined at `a = 0`; we keep that literal syntax and therefore add `ha : a ≠ 0`, so the endpoint `a = 0` (where `(-b/a; q)_n a^n` would be read as the polynomial `∏_{j<n} (a + b q^j)`) is excluded from this statement. The printed statement also leaves implicit that `(b q; q)_n` and `(b q; q)_∞` do not vanish; we add this as hypothesis `hb` (`b q^{j+1} ≠ 1` for all `j ≥ 0`). Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.3.2, printed p. 13 / PDF p. 24, equation (1.3.13); lost notebook p. 370. For `|q| < 1`: `(-a q; q)_∞ / (b q; q)_∞ = ∑_{n ≥ 0} (-b/a; q)_n a^n q^{n(n+1)/2} / ((q; q)_n (b q; q)_n)`, the series converging. The book quantifies over all complex `a`, `b`.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed term contains the quotient `-b/a`, which is undefined at `a = 0`; we keep that literal syntax and therefore add `ha : a ≠ 0`, so the endpoint `a = 0` (where `(-b/a; q)_n a^n` would be read as the polynomial `∏_{j<n} (a + b q^j)`) is excluded from this statement. The printed statement also leaves implicit that `(b q; q)_n` and `(b q; q)_∞` do not vanish; we add this as hypothesis `hb` (`b q^{j+1} ≠ 1` for all `j ≥ 0`). Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.3.2, p. 13, eq. (1.3.13).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_3_2 (a b q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ 1) :
    Summable (fun n : ℕ => qPoch (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (b * q) q n)) ∧
      qPochInf (-(a * q)) q / qPochInf (b * q) q =
        (∑' n : ℕ, qPoch (-b / a) q n * a ^ n * q ^ (n * (n + 1) / 2) /
          (qPoch q q n * qPoch (b * q) q n)) := by sorry
end RamanujanLostNotebook.PartII
