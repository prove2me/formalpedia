-- Prove2me | Theorems.hex_ad.hex_9e.Thm_RamanujanLostNotebook_PartII_entry_1_4_8
-- name    : RamanujanLostNotebook.PartII.entry_1_4_8
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:32.770171+00:00
-- url     : https://prove2.me/theorems/ad9eb845-563c-4ffb-9aab-7a24be954103
-- title:
--   Even and odd geometric decomposition
-- statement:
--   Differs from the printed source: the book asserts the identity for arbitrary complex `a` and `b`, but the two right-hand series have terms asymptotic to a nonzero constant times `(a q)^{2n}` and `(a q)^{2n+1}`, so they diverge when `|a q| ≥ 1`; we restrict to `|a q| < 1` (hypothesis `haq`, the range where the book's proof via (1.2.5) with `b ↦ a q` applies). The printed statement also leaves implicit that `(-b q; q^2)_n` and `(-b q^2; q^2)_n` do not vanish; we add this as hypothesis `hb` (`b q^{j+1} ≠ -1` for all `j ≥ 0`). The nonvanishing of `(a q; q)_∞` follows from `|a q| < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.8, printed p. 17 / PDF p. 28; lost notebook p. 16. For `|q| < 1`, `|a q| < 1` and complex `b`: `1/(a q; q)_∞ · ∑_{n ≥ 0} (a q; q)_n b^n q^{n^2} / (q^2; q^2)_n = (-b q; q^2)_∞ ∑_{n ≥ 0} (a q)^{2n} / ((q; q)_{2n} (-b q; q^2)_n) + (-b q^2; q^2)_∞ ∑_{n ≥ 0} (a q)^{2n+1} / ((q; q)_{2n+1} (-b q^2; q^2)_n)`, all three series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the book asserts the identity for arbitrary complex `a` and `b`, but the two right-hand series have terms asymptotic to a nonzero constant times `(a q)^{2n}` and `(a q)^{2n+1}`, so they diverge when `|a q| ≥ 1`; we restrict to `|a q| < 1` (hypothesis `haq`, the range where the book's proof via (1.2.5) with `b ↦ a q` applies). The printed statement also leaves implicit that `(-b q; q^2)_n` and `(-b q^2; q^2)_n` do not vanish; we add this as hypothesis `hb` (`b q^{j+1} ≠ -1` for all `j ≥ 0`). The nonvanishing of `(a q; q)_∞` follows from `|a q| < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.8, p. 17, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_8 (a b q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1)
    (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
      Summable (fun n : ℕ => (a * q) ^ (2 * n) /
        (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n)) ∧
      Summable (fun n : ℕ => (a * q) ^ (2 * n + 1) /
        (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n)) ∧
      1 / qPochInf (a * q) q *
          (∑' n : ℕ, qPoch (a * q) q n * b ^ n * q ^ (n ^ 2) / qPoch (q ^ 2) (q ^ 2) n) =
        qPochInf (-(b * q)) (q ^ 2) *
            (∑' n : ℕ, (a * q) ^ (2 * n) / (qPoch q q (2 * n) * qPoch (-(b * q)) (q ^ 2) n)) +
          qPochInf (-(b * q ^ 2)) (q ^ 2) *
            (∑' n : ℕ, (a * q) ^ (2 * n + 1) /
              (qPoch q q (2 * n + 1) * qPoch (-(b * q ^ 2)) (q ^ 2) n)) := by sorry
end RamanujanLostNotebook.PartII
