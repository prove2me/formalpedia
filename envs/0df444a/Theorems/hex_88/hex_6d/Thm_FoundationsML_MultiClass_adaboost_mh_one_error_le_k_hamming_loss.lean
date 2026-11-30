-- Prove2me | Theorems.hex_88.hex_6d.Thm_FoundationsML_MultiClass_adaboost_mh_one_error_le_k_hamming_loss
-- name    : FoundationsML.MultiClass.adaboost_mh_one_error_le_k_hamming_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:18:03.885501+00:00
-- url     : https://prove2.me/theorems/886dece4-9d6d-588f-b386-c45f4b109d32
-- title:
--   One-error of the argmax predictor $\le k\cdot$ Hamming loss (Schapire–Singer Theorem 4)
-- statement:
--   This is Theorem 4 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 16 (Section 7.2). It relates the one-error of the argmax predictor to the Hamming loss of the multi-label predictor. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.** There are $k$ labels. An observation is a pair $(x,Y)$ with a nonempty label set $Y\subseteq\{1,\dots,k\}$. Let $f(x,\ell)=\sum_t\alpha_th_t(x,\ell)$ be the combined score of AdaBoost.MH. Its multi-label prediction is
--   $$H(x)=\{\ell:\ f(x,\ell)>0\},$$
--   and its single-label prediction $H^1(x)$ is any label maximizing $f(x,\cdot)$ (Eq. (17)). The Hamming loss and the one-error with respect to a distribution $\mathcal D$ on observations are
--   $$\mathrm{hloss}_{\mathcal D}(H)=\mathbb E\Big[\tfrac1k\,|H(x)\,\Delta\,Y|\Big],\qquad \text{one-err}_{\mathcal D}(H^1)=\Pr\big[H^1(x)\notin Y\big].$$
--
--   **Statement.** For every (finitely supported) distribution $\mathcal D$ on observations with $Y\neq\emptyset$,
--   $$\text{one-err}_{\mathcal D}(H^1)\le k\cdot\mathrm{hloss}_{\mathcal D}(H).$$
--
--   Combined with the Hamming-loss bound for AdaBoost.MH, this shows that AdaBoost.MH also solves single-label multi-class problems: the training error of $H^1$ is at most $k\prod_tZ_t$ (Eq. (18)).
--
--   **Formalization Note.** The distribution is a family of nonnegative weights $D_i$ on $m$ observations $(x_i,Y_i)$. Each observation is represented by its score vector $f(x_i,\cdot)$, its label set $Y_i$, and an argmax label $H^1(x_i)$. The weights need not be normalized.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 16, Section 7.2, Eq. (17) and Theorem 4. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mh_one_error_le_k_hamming_loss (k m : ℕ) (D : Fin m → ℝ) (hD : ∀ i, 0 ≤ D i) (f : Fin m → Fin k → ℝ)
    (Y : Fin m → Finset (Fin k)) (hY : ∀ i, (Y i).Nonempty) (H1 : Fin m → Fin k)
    (hH1 : ∀ i ℓ, f i ℓ ≤ f i (H1 i)) :
    ∑ i, D i * (if H1 i ∈ Y i then 0 else 1) ≤
      k * ∑ i, D i * (((symmDiff (univ.filter (fun ℓ => 0 < f i ℓ)) (Y i)).card : ℝ) / k) := by sorry

end FoundationsML.MultiClass
