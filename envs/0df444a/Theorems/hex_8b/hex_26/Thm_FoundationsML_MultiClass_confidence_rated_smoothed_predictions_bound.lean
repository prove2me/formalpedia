-- Prove2me | Theorems.hex_8b.hex_26.Thm_FoundationsML_MultiClass_confidence_rated_smoothed_predictions_bound
-- name    : FoundationsML.MultiClass.confidence_rated_smoothed_predictions_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:40.298101+00:00
-- url     : https://prove2.me/theorems/8b261fcb-28f6-58e4-bf38-8efafa42631a
-- title:
--   Smoothed predictions: $Z\le2\sum_j\sqrt{W_-^jW_+^j}+\sqrt{2N\varepsilon}$ (Schapire–Singer Eq. (11))
-- statement:
--   This is the analysis of smoothed predictions in Section 4.2 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 10–11, Eq. (11). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.** A domain-partitioning weak hypothesis has blocks $j=1,\dots,N$. Each block carries the weighted label masses $W_+^j,W_-^j\ge0$ of a distribution, so that
--   $$\sum_j\big(W_-^j+W_+^j\big)=1.$$
--   By Eq. (8) of the source, predicting $c_j$ on block $j$ gives normalization factor $Z=\sum_j(W_+^je^{-c_j}+W_-^je^{c_j})$. To avoid infinite confidences when a mass vanishes, the source uses, for a small $\varepsilon>0$, the smoothed predictions
--   $$c_j=\tfrac12\ln\frac{W_+^j+\varepsilon}{W_-^j+\varepsilon}.$$
--
--   **Statement.**
--
--   1. Each smoothed prediction is bounded:
--   $$|c_j|\le\tfrac12\ln\frac{1+\varepsilon}{\varepsilon}.$$
--   2. Eq. (11). Smoothing degrades $Z$ only slightly:
--   $$Z=\sum_j\big(W_+^je^{-c_j}+W_-^je^{c_j}\big)\le2\sum_j\sqrt{W_-^jW_+^j}+\sqrt{2N\varepsilon}.$$
--
--   Comparing with the unsmoothed optimum $2\sum_j\sqrt{W_+^jW_-^j}$ (Eq. (10)), the loss is negligible when $\varepsilon\ll1/(2N)$. In their experiments the source's authors take $\varepsilon$ of order $1/m$.
--
--   **Formalization Note.** Unlike Eq. (9), no positivity of the masses is needed, because $\varepsilon>0$ keeps every logarithm finite.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 10-11, Section 4.2, Eq. (11). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem confidence_rated_smoothed_predictions_bound (N : ℕ) (Wp Wm : Fin N → ℝ) (hp : ∀ j, 0 ≤ Wp j) (hm : ∀ j, 0 ≤ Wm j)
    (hsum : ∑ j, (Wm j + Wp j) = 1) (ε : ℝ) (hε : 0 < ε) :
    (∀ j, |1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε))| ≤ 1 / 2 * Real.log ((1 + ε) / ε)) ∧
    ∑ j, (Wp j * Real.exp (-(1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε)))) +
        Wm j * Real.exp (1 / 2 * Real.log ((Wp j + ε) / (Wm j + ε)))) ≤
      2 * ∑ j, Real.sqrt (Wm j * Wp j) + Real.sqrt (2 * N * ε) := by sorry

end FoundationsML.MultiClass
