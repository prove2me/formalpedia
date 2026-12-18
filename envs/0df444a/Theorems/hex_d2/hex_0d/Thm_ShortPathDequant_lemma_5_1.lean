-- Prove2me | Theorems.hex_d2.hex_0d.Thm_ShortPathDequant_lemma_5_1
-- name    : ShortPathDequant.lemma_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:16.986563+00:00
-- url     : https://prove2.me/theorems/d20d2d91-4e22-562d-be5d-d9a27600a845
-- title:
--   Typical-shell estimates
-- statement:
--   Fix $k\ge1$ and $\eta\in(0,1)$. Let $A_\eta=\{t\in\{-1,1\}^n:|\mathrm{wt}(t)-q_{\eta,n}n|\le n^{2/3}\}$. There is a constant $C=C_{k,\eta}>0$ such that, for all sufficiently large $n$:
--
--   1. $2^{h(q_\eta)n-Cn^{2/3}}\le|A_\eta|\le2^{h(q_\eta)n+Cn^{2/3}}$;
--   2. for every $x\in A_\eta$, under the product distribution with parameter $q_{\eta,n}$,
--   $$2^{-h(q_\eta)n-Cn^{2/3}}\le\Pr[t=x]\le2^{-h(q_\eta)n+Cn^{2/3}};$$
--   3. under the same distribution, $\Pr[t\notin A_\eta]\le2e^{-2n^{1/3}}$.
--
--   The typical shell carries almost all the mass of the noise distribution, and every one of its points has nearly the same probability.
--
--   Differences from the source:
--   - encoding: probability and expectation under the product distribution with Pr[t_i = −1] = q → finite sums weighted by flipWeight q t = q^{wt t}(1−q)^{n−wt t}; reason: the point masses of that distribution on the finite cube; same values
--   - encoding: for all sufficiently large n → ∃ n₀ (after the constant C), ∀ n ≥ n₀; reason: standard reading; n₀ depends only on k, η
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Lemma 5.1, p. 23 (PDF 25)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Lemma 5.1** (Typical-shell estimates), arXiv:2604.12131v1, pp. 23–24 (PDF 25–26).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `C_{k,η} > 0` and `n₀` such that for all `n ≥ n₀`:
1. `2^{h(q_η)n − C n^{2/3}} ≤ |A_η| ≤ 2^{h(q_η)n + C n^{2/3}}`;
2. every `x ∈ A_η` has `2^{−h(q_η)n − C n^{2/3}} ≤ Pr[t = x] ≤ 2^{−h(q_η)n + C n^{2/3}}` under the
   product distribution with parameter `q_{η,n}`;
3. under the same distribution `Pr[t ∉ A_η] ≤ 2 e^{−2 n^{1/3}}`. -/
theorem lemma_5_1 (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((2 : ℝ) ^ (h (qEta k η) * n - Cc * (n : ℝ) ^ ((2 : ℝ) / 3))
          ≤ (typicalShell k n η).card ∧
        ((typicalShell k n η).card : ℝ)
          ≤ 2 ^ (h (qEta k η) * n + Cc * (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
      (∀ x ∈ typicalShell k n η,
        (2 : ℝ) ^ (-(h (qEta k η) * n) - Cc * (n : ℝ) ^ ((2 : ℝ) / 3))
            ≤ flipWeight (qEtaN k n η) x ∧
          flipWeight (qEtaN k n η) x
            ≤ 2 ^ (-(h (qEta k η) * n) + Cc * (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
      flipProb (qEtaN k n η) (univ.filter fun t => t ∉ typicalShell k n η)
        ≤ 2 * Real.exp (-2 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by sorry

end ShortPathDequant
