-- Prove2me | Theorems.hex_d2.hex_d9.Thm_SampQueryLB_WarmSLC_lemma_B_2
-- name    : SampQueryLB.WarmSLC.lemma_B_2
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-29T00:42:34.75831+00:00
-- url     : https://prove2.me/theorems/d2d980bd-b60a-5cee-a735-0ba6b304620c
-- title:
--   Lemma B.2 — decay of the fast part of a power sum from bounded samples: $|H_m|\le B\,24^Q3^{-m}$
-- statement:
--   This is Lemma B.2 of Zhou and Suzuki, on power sums whose nodes split into a fast group and a slow group.
--
--   Let $Q\ge0$ be an integer, let $B\ge0$, and let $d_1,\dots,d_Q$ be real numbers. Let $x_1,\dots,x_Q$ be real numbers, with repetitions allowed, each lying in $[0,\tfrac14]\cup[\tfrac34,1]$. For integers $m\ge0$ put
--
--   $$
--   F_m=\sum_{j=1}^{Q}d_j\,x_j^{m},\qquad H_m=\sum_{j:\ x_j\le 1/4}d_j\,x_j^{m}.
--   $$
--
--   If $|F_\ell|\le B$ for all $0\le\ell<Q$, then for every integer $m\ge0$
--
--   $$
--   |H_m|\ \le\ B\,24^{Q}\,3^{-m}.
--   $$
--
--   The part $H_m$ of the power sum carried by the nodes in $[0,\frac14]$ decays geometrically as soon as the values $F_0,\dots,F_{Q-1}$ of the whole sum are bounded, uniformly in the coefficients $d_j$ and in the positions of the nodes. In the source it separates the fast rates from the slow rates of an exponential sum sampled along an arithmetic progression, in the proof of the rate window lemma (Lemma B.1, the case $Q=q$ of Lemma 5.3).
--
--   **Formalization Note** The nodes and the coefficients are families indexed by `Fin Q`. The source takes the nodes in $(0,\frac14]\cup[\frac34,1]$ and $Q\ge1$, and states the bound for $m\ge Q$; here the node $0$ and $Q=0$ are allowed and the bound is stated for every $m\ge0$, with the convention $x^0=1$ also for $x=0$. The factor $3^{-m}$ is written $(1/3)^m$.
-- source:
--   H. Zhou, T. Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813, https://arxiv.org/abs/2611.05813, Appendix B.1, Lemma B.2 (Decay of the fast part from bounded samples), inequality (101), p. 93. Used in the accepted proof of `SampQueryLB.WarmSLC.lemma_5_3`.

import Mathlib

namespace SampQueryLB.WarmSLC

/-- **Lemma B.2 (decay of the fast part from bounded samples).** Zhou, Suzuki,
arXiv:2611.05813, Appendix B.1, Lemma B.2, inequality (101), p. 93.

Let `d_j` be real coefficients and `x_j` real nodes in `[0, 1/4] ∪ [3/4, 1]`, `j < Q`, with
repetitions allowed. Put `F_l = Σ_j d_j x_j^l` and `H_m = Σ_{x_j ≤ 1/4} d_j x_j^m`. If
`|F_l| ≤ B` for all `l < Q`, then `|H_m| ≤ B 24^Q 3^{-m}`.

**Formalization Note.** The source takes the nodes in `(0, 1/4] ∪ [3/4, 1]` and `Q ≥ 1`, and
states the bound for `m ≥ Q`. Here the node `0` and `Q = 0` are allowed and the bound is stated
for every `m` (with `x ^ 0 = 1` also for `x = 0`); `3^{-m}` is written `(1 / 3) ^ m`. -/
theorem lemma_B_2 {Q : ℕ} (d x : Fin Q → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j, (0 ≤ x j ∧ x j ≤ 1 / 4) ∨ (3 / 4 ≤ x j ∧ x j ≤ 1))
    (hF : ∀ l : ℕ, l < Q → |∑ j, d j * x j ^ l| ≤ B) (m : ℕ) :
    |∑ j ∈ Finset.univ.filter (fun j => x j ≤ 1 / 4), d j * x j ^ m| ≤
      B * 24 ^ Q * (1 / 3) ^ m := by sorry

end SampQueryLB.WarmSLC
