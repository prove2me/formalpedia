-- Prove2me | Theorems.hex_ab.hex_a5.Thm_RamanujanLostNotebook_PartII_entry_1_7_15
-- name    : RamanujanLostNotebook.PartII.entry_1_7_15
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:16.722471+00:00
-- url     : https://prove2.me/theorems/aba5f018-2bad-4855-a82a-1ca2b9fc9b20
-- title:
--   Homogeneous components of an inverse-base formal product
-- statement:
--   Differs from the printed source: the formal power-series identity in `a, b` is stated as the equality of its homogeneous components of each total degree `N`, for complex `a, b, q`; we take `q ≠ 0` (the literal `1/q`) and `a ≠ 0` (the literal `b / (a q^N)`), and keep the chapter convention `‖q‖ < 1`, under which no `(q; q)_j` or `(1/q; 1/q)_k` vanishes. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.7.15 (printed p. 39, PDF p. 50; notebook p. 28). With `φ(a, q) = ∑ a^n q^{n^2} / (q; q)_n`, the book asserts `φ(a, q) φ(b, 1/q) = ∑_{n ≥ 0} (b / (a q^n); 1/q)_n a^n q^{n^2} / (q; q)_n` and stresses that this is a purely formal identity in `a` and `b`: no `q` makes all series converge. Both sides are graded by total degree in `(a, b)`: the degree-`N` part of the left side is `∑_{j + k = N} a^j q^{j^2} / (q; q)_j · b^k q^{-k^2} / (1/q; 1/q)_k`, and the right side has exactly one term of degree `N`, the term `n = N` (its factor `(b / (a q^N); 1/q)_N a^N` is a homogeneous polynomial of degree `N`). The formal identity is therefore equivalent to the family of finite identities below, one for each `N`.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the formal power-series identity in `a, b` is stated as the equality of its homogeneous components of each total degree `N`, for complex `a, b, q`; we take `q ≠ 0` (the literal `1/q`) and `a ≠ 0` (the literal `b / (a q^N)`), and keep the chapter convention `‖q‖ < 1`, under which no `(q; q)_j` or `(1/q; 1/q)_k` vanishes. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.15, p. 39, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_15 (a b q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      (a ^ j * q ^ (j ^ 2) / qPoch q q j) *
        (b ^ (N - j) * q⁻¹ ^ ((N - j) ^ 2) / qPoch q⁻¹ q⁻¹ (N - j))) =
      qPoch (b / (a * q ^ N)) q⁻¹ N * a ^ N * q ^ (N ^ 2) / qPoch q q N := by sorry
end RamanujanLostNotebook.PartII
