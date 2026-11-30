-- Prove2me | Theorems.hex_cf.hex_80.Thm_FoundationsML_MultiClass_adaboost_mr_distribution_eq_gradient_weights
-- name    : FoundationsML.MultiClass.adaboost_mr_distribution_eq_gradient_weights
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:23.604896+00:00
-- url     : https://prove2.me/theorems/cf8050a1-e5a5-4ce8-a83a-8bf7ad647e04
-- title:
--   AdaBoost.MR distribution $D_t$ = normalized weights $e^{-\Delta f_t}/F$ of objective (9.26)
-- statement:
--   This identity shows that the distribution maintained by AdaBoost.MR is the normalized weight vector of the objective $F$ of (9.26) at the current iterate. Together with `adaboost_mr_coordinate_descent_step`, it identifies AdaBoost.MR with coordinate descent on $F$, as Exercise 9.4(c) asks.
--
--   Let $S=(x_1,\dots,x_m)$ with $m\ge1$, labels $y_i\in[k+1]$ with $k\ge1$, and base hypotheses $h_t:\mathcal X\times[k+1]\to\{\pm1\}$. Assume $\epsilon_s^\pm>0$ for all rounds $s<T$. Let $f_t=\sum_{s<t}\alpha_sh_s$ be the AdaBoost.MR score after $t$ rounds, and let $\Delta f_t(i,l)=f_t(x_i,y_i)-f_t(x_i,l)$ for the pair formed by $x_i$ and a wrong label $l\ne y_i$. Then for every $t\le T$ and every pair $(i,l)$,
--   $$
--   D_t(i,l)=\frac{e^{-\Delta f_t(i,l)}}{\sum_{i'}\sum_{l'\ne y_{i'}}e^{-\Delta f_t(i',l')}}=\frac{e^{-(f_t(x_i,y_i)-f_t(x_i,l))}}{F(\bar\alpha^{(t)})} .
--   $$
--
--   Here $F(\bar\alpha^{(t)})=\sum_i\sum_{l\ne y_i}e^{-(f_t(x_i,y_i)-f_t(x_i,l))}$ is the objective (9.26) at the coefficient vector of $f_t$. In the course of the proof, the normalizer satisfies $F(\bar\alpha^{(t+1)})=Z_t\,F(\bar\alpha^{(t)})$ with $Z_t=\epsilon_t^0+2\sqrt{\epsilon_t^+\epsilon_t^-}$.
--
--   **Formalization Note** AdaBoost.MR is defined in `Definitions.Def_FoundationsML_MultiClass_AdaBoostMR`. Pairs are indexed by `Fin m × Fin k`, with wrong label `(y i).succAbove j`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.4(c), objective (9.26), p. 238

import Mathlib
import Definitions.hex_60.hex_14.Def_FoundationsML_MultiClass_AdaBoostMR

namespace FoundationsML.MultiClass

theorem adaboost_mr_distribution_eq_gradient_weights {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (T : ℕ) (h : ℕ → X × Fin (k + 1) → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, 0 < MREpsPlus S y h t ∧ 0 < MREpsMinus S y h t) :
    ∀ t ≤ T, ∀ p : Fin m × Fin k, MRDist S y h t p =
      Real.exp (-MRDelta S y (MREnsemble S y h t) p) /
        ∑ q, Real.exp (-MRDelta S y (MREnsemble S y h t) q) := by sorry

end FoundationsML.MultiClass
