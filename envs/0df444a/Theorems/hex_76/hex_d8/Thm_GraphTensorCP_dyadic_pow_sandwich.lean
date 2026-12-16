-- Prove2me | Theorems.hex_76.hex_d8.Thm_GraphTensorCP_dyadic_pow_sandwich
-- name    : GraphTensorCP_dyadic_pow_sandwich
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-16T01:09:46.554764+00:00
-- url     : https://prove2.me/theorems/76d88088-4005-56d2-a972-bcdcf67476e1
-- title:
--   Dyadic power sandwich and logarithmic base-change identity
-- statement:
--   Let $q \ge 2$ be an integer. For every positive integer $N \ge 1$, setting $d_N = \lfloor N \log_2 q \rfloor \ge 1$, the integer power $q^N$ satisfies the dyadic sandwich
--
--   $$2^{d_N} \le q^N \le 2^{d_N + 1}.$$
--
--   Consequently, if real numbers $v_2, v_q \ge 1$ satisfy $v_2^{d_N} \le v_q^N \le v_2^{d_N + 1}$ for all $N \ge 1$, then passing to base-$2$ logarithms and letting $N \to \infty$ yields
--
--   $$\log_2 v_q = (\log_2 q)\,\log_2 v_2.$$
--
--   This real-analytic lemma is used to relate spectral values of base-$q$ edge tensors to those of base-$2$ edge tensors.
-- source:
--   Huanyi Zhou, Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds, https://arxiv.org/abs/2610.34273 (v3, 2026), Section 2.5, Proof of Corollary 2.24 & Lemma 2.25

import Mathlib

theorem GraphTensorCP_dyadic_pow_sandwich {q : ℕ} (hq : 2 ≤ q) :
    (∀ N : ℕ, 1 ≤ N →
      let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
      1 ≤ d ∧ 2 ^ d ≤ q ^ N ∧ q ^ N ≤ 2 ^ (d + 1)) ∧
    (∀ {v₂ vq : ℝ}, 1 ≤ v₂ → 1 ≤ vq →
      (∀ N : ℕ, 1 ≤ N →
        let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
        v₂ ^ d ≤ vq ^ N ∧ vq ^ N ≤ v₂ ^ (d + 1)) →
      Real.logb 2 vq = Real.logb 2 (q : ℝ) * Real.logb 2 v₂) := by sorry
