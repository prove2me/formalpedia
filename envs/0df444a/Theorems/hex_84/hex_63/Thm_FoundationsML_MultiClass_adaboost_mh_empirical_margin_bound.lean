-- Prove2me | Theorems.hex_84.hex_63.Thm_FoundationsML_MultiClass_adaboost_mh_empirical_margin_bound
-- name    : FoundationsML.MultiClass.adaboost_mh_empirical_margin_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:28:09.296056+00:00
-- url     : https://prove2.me/theorems/84633c85-0e04-40ae-8d8a-a58d90d633d1
-- title:
--   AdaBoost.MH empirical margin loss $\le 2^T\prod_t\sqrt{\epsilon_t^{1-\rho}(1-\epsilon_t)^{1+\rho}}$
-- statement:
--   This is the empirical margin-loss bound for AdaBoost.MH: the multi-label counterpart of Theorem 7.7, obtained, as Section 9.3.2 indicates, from the fact that AdaBoost.MH is AdaBoost run on the split sample $S'$.
--
--   Let $S=(x_1,\dots,x_m)$ with $m\ge1$, multi-labels $y_i\in\{-1,+1\}^k$ with $k\ge1$, and base classifiers $h_t:\mathcal X\times[k]\to\{-1,+1\}$ for rounds $t=1,\dots,T$. Assume $0<\epsilon_t<\frac12$ for all $t$, where $\epsilon_t$ are the weighted errors of AdaBoost.MH (Figure 9.1). Let $f_T=\sum_t\alpha_th_t$, and let $\bar f=f_T/\sum_t\alpha_t$ be the normalized combination. Then for every $\rho>0$,
--   $$
--   \frac1{mk}\sum_{i=1}^m\sum_{l=1}^k\Phi_\rho\big(y_i[l]\,\bar f(x_i,l)\big)\;\le\;2^T\prod_{t=1}^T\sqrt{\epsilon_t^{\,1-\rho}(1-\epsilon_t)^{1+\rho}},
--   $$
--   where $\Phi_\rho(u)=\min\big(1,\max(0,1-u/\rho)\big)$ is the $\rho$-margin loss.
--
--   Combined with margin-based generalization bounds, this controls the generalization error of AdaBoost.MH in terms of the edges $\frac12-\epsilon_t$.
--
--   **Formalization Note** AdaBoost.MH is defined in `Definitions.Def_FoundationsML_MultiClass_AdaBoostMH`, and $\Phi_\rho$ is `FoundationsML.Boosting.PhiRho`. The real exponents use `Real.rpow`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.2, Figure 9.1 and the paragraph after it (p. 223), combined with Theorem 7.7 (p. 159)

import Mathlib
import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH
import Definitions.hex_dd.hex_1a.Def_FoundationsML_Boosting_PhiRho

open FoundationsML.Boosting

namespace FoundationsML.MultiClass

theorem adaboost_mh_empirical_margin_bound {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (Y : Fin m → Fin k → ℝ) (hY : ∀ i l, Y i l = 1 ∨ Y i l = -1)
    (T : ℕ) (h : ℕ → X × Fin k → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hweak : ∀ t < T, 0 < MHEpsilon S Y h t ∧ MHEpsilon S Y h t < 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ) :
    (1 / ((m : ℝ) * k)) * ∑ q : Fin m × Fin k, PhiRho ρ (Y q.1 q.2 *
        (MHEnsemble S Y h T (S q.1, q.2) /
          ∑ t ∈ Finset.range T, AdaBoostAlpha (MHEpsilon S Y h t))) ≤
      2 ^ T * ∏ t ∈ Finset.range T,
        Real.sqrt ((MHEpsilon S Y h t) ^ (1 - ρ) * (1 - MHEpsilon S Y h t) ^ (1 + ρ)) := by sorry

end FoundationsML.MultiClass
