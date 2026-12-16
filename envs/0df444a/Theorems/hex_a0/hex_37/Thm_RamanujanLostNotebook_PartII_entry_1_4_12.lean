-- Prove2me | Theorems.hex_a0.hex_37.Thm_RamanujanLostNotebook_PartII_entry_1_4_12
-- name    : RamanujanLostNotebook.PartII.entry_1_4_12
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:22.076983+00:00
-- url     : https://prove2.me/theorems/a037bcb3-f4ac-4ae6-a4f5-eba0c8cbbb12
-- title:
--   Gaussian transformation with an integer base change
-- statement:
--   All analytic parameters are complex. Entry 1.4.12 ((1.4.20), printed p. 19, lost notebook p. 10). For `‖q‖ < 1`, `‖a‖ < 1`, `‖b‖ < 1` and every positive integer `n`, `(-b q^n; q^n)_∞ ∑_{m ≥ 0} a^m q^{m(m+1)/2} / ((q; q)_m (-b q^n; q^n)_m) = (-a q; q)_∞ ∑_{m ≥ 0} b^m q^{n m(m+1)/2} / ((q^n; q^n)_m (-a q; q)_{nm})`. The exponent `n m(m+1)/2` is written `n * (m * (m + 1) / 2)` (exact, since `m(m+1)` is even). Under the printed hypotheses every denominator is nonzero, so no condition is added; both series are asserted summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.12, p. 19, eq. (1.4.20).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_12 (a b q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hn : 0 < n) :
    Summable (fun m : ℕ =>
      a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m)) ∧
    Summable (fun m : ℕ =>
      b ^ m * q ^ (n * (m * (m + 1) / 2)) / (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m))) ∧
    qPochInf (-b * q ^ n) (q ^ n) *
        (∑' m : ℕ, a ^ m * q ^ (m * (m + 1) / 2) / (qPoch q q m * qPoch (-b * q ^ n) (q ^ n) m)) =
      qPochInf (-a * q) q *
        (∑' m : ℕ, b ^ m * q ^ (n * (m * (m + 1) / 2)) /
          (qPoch (q ^ n) (q ^ n) m * qPoch (-a * q) q (n * m))) := by sorry
end RamanujanLostNotebook.PartII
