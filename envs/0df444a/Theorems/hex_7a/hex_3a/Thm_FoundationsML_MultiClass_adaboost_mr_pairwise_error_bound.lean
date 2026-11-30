-- Prove2me | Theorems.hex_7a.hex_3a.Thm_FoundationsML_MultiClass_adaboost_mr_pairwise_error_bound
-- name    : FoundationsML.MultiClass.adaboost_mr_pairwise_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:28:34.449732+00:00
-- url     : https://prove2.me/theorems/7a3a99c6-642e-4290-a0ad-dffb049cab1d
-- title:
--   AdaBoost.MR = RankBoost on pairs: pairwise error $\le\exp(-2\sum_t((\epsilon_t^+-\epsilon_t^-)/2)^2)$
-- statement:
--   This answers Exercise 9.4(c) and the empirical part of 9.4(e). AdaBoost.MR coincides exactly with RankBoost applied to the ranking problem whose items are the pairs $(x,y)\in\mathcal X\times\mathcal Y$. The ranking target prefers $(x_i,y_i)$ to $(x_i,l)$ for every training point $i$ and every wrong label $l\ne y_i$. Consequently, the RankBoost guarantee transfers.
--
--   Let $S=(x_1,\dots,x_m)$ with $m\ge1$ and labels $y_i\in[k+1]$ with $k\ge1$, and let $h_t:\mathcal X\times[k+1]\to\{-1,+1\}$ for $t=1,\dots,T$. Assume $\epsilon_t^+>0$ and $\epsilon_t^->0$ for all $t$, where $\epsilon_t^\pm$ are the weights, under the AdaBoost.MR distribution $D_t$, of the pairs ranked correctly or incorrectly by $h_t$. Let $f_T=\sum_t\alpha_th_t$ with $\alpha_t=\frac14\log(\epsilon_t^+/\epsilon_t^-)$. Then the empirical pairwise error satisfies
--   $$
--   \frac1{mk}\sum_{i=1}^m\sum_{l\ne y_i}\mathbf 1\big[f_T(x_i,y_i)-f_T(x_i,l)\le0\big]\;\le\;\exp\Big(-2\sum_{t=1}^T\Big(\frac{\epsilon_t^+-\epsilon_t^-}{2}\Big)^2\Big).
--   $$
--
--   In particular, if every $h_t$ has edge $\frac{\epsilon_t^+-\epsilon_t^-}2\ge\gamma>0$, the pairwise error is at most $e^{-2\gamma^2T}$. Moreover, any point $x_i$ misclassified by $\operatorname{argmax}_lf_T(x_i,l)$ contributes at least one misranked pair, so the multi-class training error is at most $k$ times this bound.
--
--   **Formalization Note** AdaBoost.MR is defined in `Definitions.Def_FoundationsML_MultiClass_AdaBoostMR`. The proof identifies it with the platform's RankBoost (`FoundationsML.Ranking`) run on the rankers $(h_t+1)/2\in\{0,1\}$ over the $mk$ pairs, and applies Theorem 10.3.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.4(c),(e), p. 238, with Theorem 10.3 (RankBoost empirical error), p. 247

import Mathlib
import Definitions.hex_60.hex_14.Def_FoundationsML_MultiClass_AdaBoostMR

namespace FoundationsML.MultiClass

theorem adaboost_mr_pairwise_error_bound {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (T : ℕ) (h : ℕ → X × Fin (k + 1) → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, 0 < MREpsPlus S y h t ∧ 0 < MREpsMinus S y h t) :
    MRPairError S y (MREnsemble S y h T) ≤
      Real.exp (-2 * ∑ t ∈ Finset.range T, ((MREpsPlus S y h t - MREpsMinus S y h t) / 2) ^ 2) := by sorry

end FoundationsML.MultiClass
