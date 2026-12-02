-- Prove2me | Theorems.hex_49.hex_60.Thm_GMCPBandit_Regret_explore_mean_lower
-- name    : GMCPBandit.Regret.explore_mean_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:09.039581+00:00
-- url     : https://prove2.me/theorems/4960e304-8502-556f-90f8-ade0800c2f6e
-- title:
--   Lower bound on the expected number of random samples: $\sum_{s\le T}\min\{1,t_0/s\}\ge t_0(\log(T+1)-1-\log t_0)$
-- statement:
--   For every real $t_0\ge1$ and every integer $T\ge0$,
--   $$
--   \sum_{s=1}^T\min\Big\{1,\frac{t_0}s\Big\}\ \ge\ t_0\big(\log(T+1)-1-\log t_0\big).
--   $$
--
--   Under the $\epsilon$-decay random sampling method a random sample is drawn at time $s$ with probability $\min\{1,t_0/s\}$. So the left side is the expected number of random samples up to time $T$, and dividing by $|\mathcal K|$ gives the expected random sample size $\mathbb E\,n_k(T)$ of each decision ((EC.1)). The inequality is the lower half of (EC.5) in the proof of Proposition 2, with explicit constants. With $t_0=2C_0|\mathcal K|$ it shows $\mathbb E\,n_k(T)\ge C_0\log(T+1)$ as soon as $\log(T+1)\ge2(1+\log t_0)$. Combined with the Chernoff bound `random_sample_size_chernoff`, the random sample of every decision then has size at least $C_0\log(T+1)/2$ with probability at least $1-(T+1)^{-C_0/10}$.
--
--   **Formalization Note** With $m=\lfloor t_0\rfloor$, every $s>m$ has $\min\{1,t_0/s\}=t_0/s$. The bound follows from $\log(T+1)\le H_T$ and $H_m\le1+\log m\le1+\log t_0$ for the harmonic numbers $H_n$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec1, proof of Proposition 2, (EC.1)–(EC.5) (bounds on E[n_k] via ∫ 1/t dt)

import Mathlib

namespace GMCPBandit.Regret

/-- **Expected number of random samples, lower bound** ((EC.2)–(EC.5) in the proof of Proposition 2).
For `t₀ ≥ 1` and every horizon `T`, `∑_{s=1}^T min{1, t₀/s} ≥ t₀ (log(T+1) − 1 − log t₀)`. -/
theorem explore_mean_lower (t0 : ℝ) (ht0 : 1 ≤ t0) (T : ℕ) :
    t0 * (Real.log ((T : ℝ) + 1) - 1 - Real.log t0) ≤ ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) := by sorry

end GMCPBandit.Regret
