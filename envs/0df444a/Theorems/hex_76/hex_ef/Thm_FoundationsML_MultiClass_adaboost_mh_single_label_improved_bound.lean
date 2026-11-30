-- Prove2me | Theorems.hex_76.hex_ef.Thm_FoundationsML_MultiClass_adaboost_mh_single_label_improved_bound
-- name    : FoundationsML.MultiClass.adaboost_mh_single_label_improved_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:31.343881+00:00
-- url     : https://prove2.me/theorems/76ef8c11-9fec-4bb9-a1ae-8063dc5f9e86
-- title:
--   Single-label AdaBoost.MH: training error of $H^1\le\frac k2\prod_tZ_t$ (Schapire–Singer Eq. (19))
-- statement:
--   This is the improved training-error bound, Eq. (19), for single-label AdaBoost.MH with the argmax output hypothesis. It appears in Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 16–17 and 20 (Eqs. (17)–(19) and (21)). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.**
--
--   - There are $m\ge1$ training examples $(x_i,y_i)$ with labels $y_i\in\mathcal Y=\{1,\dots,k\}$, $k\ge1$.
--   - AdaBoost.MH treats each label as a binary problem: $Y_i[\ell]=+1$ if $\ell=y_i$ and $-1$ otherwise.
--   - It starts from $D_1(i,\ell)=1/(mk)$ and, for weak hypotheses $h_t$ and weights $\alpha_t$, updates
--   $$D_{t+1}(i,\ell)=\frac{D_t(i,\ell)\,e^{-\alpha_tY_i[\ell]h_t(x_i,\ell)}}{Z_t},$$
--   where $Z_t$ is the normalization factor $Z_t=\sum_{i,\ell}D_t(i,\ell)\,e^{-\alpha_tY_i[\ell]h_t(x_i,\ell)}$.
--   - The final hypothesis of Eq. (17) predicts
--   $$H^1(x)=\arg\max_\ell\sum_{t=1}^T\alpha_th_t(x,\ell).$$
--
--   **Statement.** Count a training mistake whenever some wrong label $\ell\ne y_i$ has score at least that of $y_i$; this counts ties against the algorithm. Then the training error of $H^1$ satisfies
--   $$\frac1m\Big|\Big\{i:\exists\,\ell\ne y_i,\ \sum_t\alpha_th_t(x_i,y_i)\le\sum_t\alpha_th_t(x_i,\ell)\Big\}\Big|\le\frac k2\prod_{t=1}^TZ_t.$$
--
--   This halves the bound $k\prod_tZ_t$ of Eq. (18), which follows from Theorem 4.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 16-17 Section 7.2 Eqs. (17)-(19), p. 20 Eq. (21) and the paragraph deriving Eq. (19) from Theorem 5. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Chapter 9

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mh_single_label_improved_bound (m k T : ℕ) (hm : 0 < m) (hk : 0 < k) (y : Fin m → Fin k)
    (α : ℕ → ℝ) (h : ℕ → Fin m → Fin k → ℝ) (D : ℕ → Fin m → Fin k → ℝ) (Z : ℕ → ℝ)
    (hD0 : ∀ i l, D 0 i l = 1 / ((m : ℝ) * k))
    (hZ : ∀ t, Z t = ∑ i, ∑ l, D t i l *
      Real.exp (-(α t * (if l = y i then 1 else -1) * h t i l)))
    (hD : ∀ t i l, D (t + 1) i l = D t i l *
      Real.exp (-(α t * (if l = y i then 1 else -1) * h t i l)) / Z t) :
    ((univ.filter (fun i => ∃ l, l ≠ y i ∧
        ∑ t ∈ range T, α t * h t i (y i) ≤ ∑ t ∈ range T, α t * h t i l)).card : ℝ) / m ≤
      k / 2 * ∏ t ∈ range T, Z t := by sorry

end FoundationsML.MultiClass
