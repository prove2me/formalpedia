-- Prove2me | Theorems.hex_cf.hex_02.Thm_GeneralQPA_lemma_S4_20
-- name    : GeneralQPA.lemma_S4_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:49.740479+00:00
-- url     : https://prove2.me/theorems/cf02ee33-5bc5-5fbc-a520-369e37e02465
-- title:
--   Lemma S4.20 — signed extensive products grow at most polynomially
-- statement:
--   Fix $C>0$ and integers $t,c$. For a positive integer $m\le Cn$ and $\delta$ with $n\delta+c\in\mathbb Z$, let $P_n=\prod_{r=1}^m\big(1-\frac{t}{n\delta+c+r}\big)$. If $n\delta+c+r\ne0$ for all $1\le r\le m$, then
--
--   $$|P_n|=O^{(n)}_{t,C}(n^{2|t|}),$$
--
--   uniformly over all such $m$ (and, as the subscript states, over $\delta$ and $c$).
--
--   Differences from the source:
--   - encoding: δ and c with nδ + c ∈ ℤ → the integer a = nδ + c; reason: only nδ + c enters P_n
--   - reading: O^{(n)}_{t,C}(n^{2|t|}) uniformly over all such m → one constant K, N for all m, δ and c; reason: the subscript lists only t and C (Section S1 A)
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.20, p. 32 (PDF 48)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.20 (Polynomial bound for signed extensive products), PDF 48. Fix `C > 0` and
`t ∈ ℤ`. For `1 ≤ m ≤ Cn` and an integer `a = nδ + c` with `a + r ≠ 0` for `1 ≤ r ≤ m`,
`P_n = Π_{r=1}^{m} (1 − t/(nδ + c + r))` satisfies `|P_n| = O^{(n)}_{t,C}(n^{2|t|})`, uniformly in `m`
(and in `δ`, `c`). -/
theorem lemma_S4_20 (C : ℝ) (hC : 0 < C) (t : ℤ) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (a : ℤ) (m : ℕ), 1 ≤ m → (m : ℝ) ≤ C * n →
      (∀ r ∈ Finset.Icc 1 m, a + (r : ℤ) ≠ 0) →
        |∏ r ∈ Finset.Icc 1 m, (1 - (t : ℝ) / ((a : ℝ) + r))| ≤ K * (n : ℝ) ^ (2 * t.natAbs) := by sorry

end GeneralQPA
