-- Prove2me | Theorems.hex_67.hex_f5.Thm_RamanujanLostNotebook_PartII_entry_1_7_20_a
-- name    : RamanujanLostNotebook.PartII.entry_1_7_20_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:03.786212+00:00
-- url     : https://prove2.me/theorems/67f52e4e-e558-4dd1-b6f2-bd69771bd010
-- title:
--   Quadratic-series recurrence
-- statement:
--   Differs from the printed source: for `m = 0` the series `φ(a) = ∑ (a q^n)^j / (q; q)_j` diverges unless `‖a q^n‖ < 1` (witness `m = n = 0`, `q = 1/2`, `a = 2`: the terms are at least `2^j`), so we add the hypothesis `m = 0 → ‖a * q ^ n‖ < 1` (`hm`); for `m ≥ 1` no condition on `a` is needed. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.7.20, first assertion (1.7.24) (printed p. 42, PDF p. 53; notebook p. 57). For nonnegative integers `m, n` and `φ = ch01Phi1720 m n q`: `φ(a) = φ(a q) + a q^{m+n} φ(a q^{2m})`.
--
--   **Discrepancy from the printed source.** Differs from the printed source: for `m = 0` the series `φ(a) = ∑ (a q^n)^j / (q; q)_j` diverges unless `‖a q^n‖ < 1` (witness `m = n = 0`, `q = 1/2`, `a = 2`: the terms are at least `2^j`), so we add the hypothesis `m = 0 → ‖a * q ^ n‖ < 1` (`hm`); for `m ≥ 1` no condition on `a` is needed. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.20, p. 42, eq. (1.7.24).

import Mathlib
import Definitions.hex_b8.hex_d4.Def_RamanujanLostNotebook_PartII_ch01_ch01Phi1720
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_20_a (m n : ℕ) (a q : ℂ) (hq : ‖q‖ < 1) (hm : m = 0 → ‖a * q ^ n‖ < 1) :
    Summable (fun j : ℕ => a ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) ∧
    Summable (fun j : ℕ => (a * q) ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) ∧
    Summable (fun j : ℕ => (a * q ^ (2 * m)) ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j) ∧
    ch01Phi1720 m n q a =
      ch01Phi1720 m n q (a * q) + a * q ^ (m + n) * ch01Phi1720 m n q (a * q ^ (2 * m)) := by sorry
end RamanujanLostNotebook.PartII
