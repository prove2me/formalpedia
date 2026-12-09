-- Prove2me | Theorems.hex_a3.hex_ce.Thm_RobustLindbladLearn_lemma_3_4
-- name    : RobustLindbladLearn.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:29:14.151278+00:00
-- url     : https://prove2.me/theorems/a3ce2e69-7691-57c1-8d7a-91850e6d8ec6
-- title:
--   Lemma 3.4 — stability of the descending extension recursion: e_s ≤ C_{k−s} n^{k−s} ε_L
-- statement:
--   Lemma 3.4 (Stability of the descending extension recursion), arXiv:2606.23652v2, p. 15. Fix k ≥ 1. There are constants C_0, …, C_{k−1} (depending only on k) such that for every number of qubits n ≥ 1, every ε_L and all e_1, …, e_k ≥ 0 with e_s ≤ ε_L + Σ_{t=1}^{k−s} C(n−s, t) 3^t e_{s+t} (1 ≤ s ≤ k), one has e_s ≤ C_{k−s} n^{k−s} ε_L for 1 ≤ s ≤ k.
--
--   Differences from the source:
--   - reading: "Fix k" (n the number of qubits) → k ≥ 1 and n ≥ 1; reason: S1 (n ≥ 1 qubits, k ≥ 1); at n = 0 the claimed bound 0 would be false while the recursion only gives ε_L
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.4, p. 15

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.4 (Stability of the descending extension recursion), arXiv:2606.23652v2, p. 15. Fix
`k ≥ 1`. There are constants `C_0, …, C_{k−1}` (depending only on `k`) such that for every number of
qubits `n ≥ 1`, every `ε_L` and all `e_1, …, e_k ≥ 0` with
`e_s ≤ ε_L + Σ_{t=1}^{k−s} C(n−s, t) 3^t e_{s+t}` (`1 ≤ s ≤ k`), one has
`e_s ≤ C_{k−s} n^{k−s} ε_L` for `1 ≤ s ≤ k`. -/
theorem lemma_3_4 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ → ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ (εL : ℝ) (e : ℕ → ℝ),
      (∀ s ∈ Finset.Icc 1 k, 0 ≤ e s) →
      (∀ s ∈ Finset.Icc 1 k, e s ≤ εL + ∑ t ∈ Finset.Icc 1 (k - s),
        (Nat.choose (n - s) t : ℝ) * 3 ^ t * e (s + t)) →
      ∀ s ∈ Finset.Icc 1 k, e s ≤ C (k - s) * (n : ℝ) ^ (k - s) * εL := by sorry

end RobustLindbladLearn
