-- Prove2me | Theorems.hex_9f.hex_07.Thm_RamanujanLostNotebook_PartII_entry_1_7_17
-- name    : RamanujanLostNotebook.PartII.entry_1_7_17
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:57.891236+00:00
-- url     : https://prove2.me/theorems/9f07d69b-9a74-41b0-8828-6e7027cef2cd
-- title:
--   Quadratic product with symmetric inverse powers
-- statement:
--   Differs from the printed source: the printed factors contain negative powers of `q`, so we assume `q ≠ 0` (hypothesis `hq0`); the case `q = 0` would need the polynomial rewrite `q^n ∏_{i<n} (a q^i + b q^{n-1-i})` of each numerator, which we do not use. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.7.17 (printed p. 40, PDF p. 51; notebook p. 57). With `φ(a) = ∑_{n ≥ 0} a^n q^{n(n+1)/2} / (q^2; q^2)_n`, `φ(a) φ(b) = ∑_{n ≥ 0} (a + b q^{n-1})(a + b q^{n-3}) ⋯ (a + b q^{1-n}) q^{n(n+1)/2} / (q^2; q^2)_n`. The n-th numerator is `∏_{i=0}^{n-1} (a + b q^{n-1-2i})`, written with integer powers of `q`. No denominator hypothesis is needed: `(q^2; q^2)_n ≠ 0` for `‖q‖ < 1`.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed factors contain negative powers of `q`, so we assume `q ≠ 0` (hypothesis `hq0`); the case `q = 0` would need the polynomial rewrite `q^n ∏_{i<n} (a q^i + b q^{n-1-i})` of each numerator, which we do not use. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.17, p. 40, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_17 (a b q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ => b ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    Summable (fun n : ℕ =>
      (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
        q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) ∧
    (∑' n : ℕ, a ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) *
        (∑' n : ℕ, b ^ n * q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) =
      (∑' n : ℕ,
        (∏ i ∈ Finset.range n, (a + b * q ^ ((n : ℤ) - 1 - 2 * (i : ℤ)))) *
          q ^ (n * (n + 1) / 2) / qPoch (q ^ 2) (q ^ 2) n) := by sorry
end RamanujanLostNotebook.PartII
