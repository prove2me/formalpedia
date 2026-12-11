-- Prove2me | Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4
-- name    : OracleDistill.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:35.114724+00:00
-- url     : https://prove2.me/theorems/7e0d24ba-e92e-5b16-91e4-cf65e5d5eeb8
-- title:
--   Lemma 4 — entropy bounds on binomial coefficients and Hamming-ball sizes Mr
-- statement:
--   (Entropy bounds on binomial sums; arXiv:2609.31596v1, Lemma 4, p. 31). Let `n ≥ 1`. For every integer `0 ≤ w ≤ n`, `C(n,w) ≥ 2^{nH(w/n)}/(n+1)` (A4), and the partial binomial sums `M_r = ∑_{k=0}^r C(n,k)` satisfy `M_r ≤ 2^{nH(λ)}` for any `0 < λ ≤ 1/2` and integer `r ≤ λn` (A5). In particular, `2^{nH(r/n)}/(n+1) ≤ C(n,r) ≤ M_r ≤ 2^{nH(r/n)}` for every integer `1 ≤ r ≤ n/2`. With `H̄(x) = H(min{x, 1/2})`, `M_r ≤ 2^{nH̄(r/n)}` for every integer `0 ≤ r ≤ n` (A6).
--
--   Differences from the source:
--   - encoding: H in bits → H2 x = binEntropy x / ln 2; reason: Lean convention; same values
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 4, p. 31

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 4** (Entropy bounds on binomial sums; arXiv:2609.31596v1, Lemma 4, p. 31). Let `n ≥ 1`.
For every integer `0 ≤ w ≤ n`, `C(n,w) ≥ 2^{nH(w/n)}/(n+1)` (A4), and the partial binomial sums
`M_r = ∑_{k=0}^r C(n,k)` satisfy `M_r ≤ 2^{nH(λ)}` for any `0 < λ ≤ 1/2` and integer `r ≤ λn` (A5).
In particular, `2^{nH(r/n)}/(n+1) ≤ C(n,r) ≤ M_r ≤ 2^{nH(r/n)}` for every integer `1 ≤ r ≤ n/2`.
With `H̄(x) = H(min{x, 1/2})`, `M_r ≤ 2^{nH̄(r/n)}` for every integer `0 ≤ r ≤ n` (A6). -/
theorem lemma_4 (n : ℕ) (hn : 1 ≤ n) :
    (∀ w : ℕ, w ≤ n →
      (2 : ℝ) ^ ((n : ℝ) * H2 ((w : ℝ) / n)) / (n + 1) ≤ (n.choose w : ℝ)) ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 / 2 → ∀ r : ℕ, (r : ℝ) ≤ lam * n →
      (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 lam)) ∧
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ (n : ℝ) / 2 →
      (2 : ℝ) ^ ((n : ℝ) * H2 ((r : ℝ) / n)) / (n + 1) ≤ (n.choose r : ℝ) ∧
      (n.choose r : ℝ) ≤ (Mr n r : ℝ) ∧
      (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((r : ℝ) / n))) ∧
    (∀ r : ℕ, r ≤ n → (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Hbar ((r : ℝ) / n))) := by sorry

end OracleDistill
