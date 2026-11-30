-- Prove2me | Theorems.hex_ac.hex_bb.Thm_FoundationsML_MultiClass_adaboost_alt_training_error_guarantee
-- name    : FoundationsML.MultiClass.adaboost_alt_training_error_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:57:36.505504+00:00
-- url     : https://prove2.me/theorems/acbba179-f57d-580b-b260-9d3257ab5253
-- title:
--   Exercise 9.3: training-error guarantee for coordinate descent on $G$
-- statement:
--   This is the performance guarantee asked for in Exercise 9.3 of Mohri, Rostamizadeh and Talwalkar, *Foundations of Machine Learning* (2nd ed., p. 237): coordinate descent applied to the alternative multi-class boosting objective $G$ of Eq. (9.25).
--
--   **Setting.**
--   1. $S=((x_1,y_1),\dots,(x_m,y_m))$ is a multi-label sample with $m\ge1$, where $y_i\in\{-1,+1\}^k$ and $k\ge1$.
--   2. The base hypotheses $h_1,\dots,h_N:X\times\{1,\dots,k\}\to[-1,1]$ are fixed.
--   3. For a weight vector $\alpha\in\mathbb R^N$, let $f_\alpha=\sum_j\alpha_jh_j$ and
--   $$G(\alpha)=\sum_{i=1}^me^{-\frac1k\sum_{l=1}^ky_i[l]f_\alpha(x_i,l)}.$$
--   4. For a coordinate $j$, the normalized edge is
--   $$r(\alpha,j)=\frac{\sum_ie^{-\frac1k\sum_ly_i[l]f_\alpha(x_i,l)}\cdot\frac1k\sum_ly_i[l]h_j(x_i,l)}{G(\alpha)}.$$
--
--   Coordinate descent starts at $\alpha_0=0$. At round $t$ it picks a coordinate $j_t$ with $|r_t|<1$, where $r_t=r(\alpha_t,j_t)$, and sets
--   $$\alpha_{t+1}=\alpha_t+\tfrac12\ln\frac{1+r_t}{1-r_t}\,e_{j_t}.$$
--
--   **Statement.** After $T$ rounds:
--   1. $G(\alpha_T)\le m\prod_{t<T}\sqrt{1-r_t^2}$;
--   2. the fraction of training points whose average label margin is non-positive satisfies
--   $$\frac1m\Big|\Big\{i:\sum_{l=1}^ky_i[l]f_{\alpha_T}(x_i,l)\le0\Big\}\Big|\le\prod_{t<T}\sqrt{1-r_t^2};$$
--   3. $\prod_{t<T}\sqrt{1-r_t^2}\le\exp\!\big(-\tfrac12\sum_{t<T}r_t^2\big)$.
--
--   So, as long as the selected base hypotheses keep edges $|r_t|\ge\gamma>0$, the training error decays like $e^{-\gamma^2T/2}$. This is the analogue for $G$ of the AdaBoost.MH guarantee.
--
--   **Formalization Note.** Labels are Booleans, with `true` read as $+1$. The iterates $\alpha_t$ and the selected coordinates $j_t$ are arbitrary sequences constrained by the update rule for $t<T$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 237 (PDF p. 254), Exercise 9.3, objective G of Eq. (9.25): 'Give theoretical guarantees for the performance of the algorithm'

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_alt_training_error_guarantee {X : Type*} (k m N : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, -1 ≤ h j z ∧ h j z ≤ 1) (T : ℕ) (jsel : ℕ → Fin N) (α : ℕ → Fin N → ℝ) :
    let G : (Fin N → ℝ) → ℝ := fun a => ∑ i, Real.exp (-((1 / (k : ℝ)) *
      ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l)))
    let r : (Fin N → ℝ) → Fin N → ℝ := fun a j0 => (∑ i, Real.exp (-((1 / (k : ℝ)) *
      ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, a j * h j (S i, l))) *
        ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / G a
    α 0 = 0 →
    (∀ t < T, -1 < r (α t) (jsel t) ∧ r (α t) (jsel t) < 1) →
    (∀ t < T, α (t + 1) = α t + ((1 / 2) * Real.log ((1 + r (α t) (jsel t)) /
      (1 - r (α t) (jsel t)))) • (Pi.single (jsel t) (1 : ℝ) : Fin N → ℝ)) →
    G (α T) ≤ m * ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) ∧
      (1 / (m : ℝ)) * (∑ i, (if ∑ l, (if y i l then (1 : ℝ) else -1) *
          ∑ j, α T j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
        ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) ∧
      ∏ t ∈ Finset.range T, Real.sqrt (1 - r (α t) (jsel t) ^ 2) ≤
        Real.exp (-(∑ t ∈ Finset.range T, r (α t) (jsel t) ^ 2) / 2) := by sorry

end FoundationsML.MultiClass
