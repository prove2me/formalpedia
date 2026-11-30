-- Prove2me | Theorems.hex_7a.hex_fd.Thm_FoundationsML_MultiClass_adaboost_mo_training_error_bound
-- name    : FoundationsML.MultiClass.adaboost_mo_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:40:57.245554+00:00
-- url     : https://prove2.me/theorems/7afd1ed5-9c49-44fd-9264-16042c2da2d8
-- title:
--   AdaBoost.MO training error $\le\frac{2k'}{\rho}\prod_tZ_t$ (Variant 1) and $\frac{k'}{\rho}\prod_tZ_t$ (Variant 2)
-- statement:
--   This is Theorem 5 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 18–20. It is the training-error bound for AdaBoost.MO, the output-code reduction of multiclass to multi-label boosting. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH and the ECOC reductions.
--
--   **Setting.**
--
--   - There are $m\ge1$ training examples $(x_i,y_i)$ with labels $y_i\in\mathcal Y=\{1,\dots,k\}$.
--   - A code $\lambda:\mathcal Y\to2^{\mathcal Y'}$ maps each label to a subset of an output label set $\mathcal Y'$ with $k'\ge1$ elements. Write $\lambda(\ell)[y']=+1$ if $y'\in\lambda(\ell)$ and $-1$ otherwise.
--   - Let $\rho>0$ be a lower bound on the minimum distance of the code:
--   $$\rho\le|\lambda(\ell_1)\,\triangle\,\lambda(\ell_2)|\quad\text{for all }\ell_1\ne\ell_2.$$
--
--   AdaBoost.MH (Figure 2) is run for $T$ rounds on the relabeled data $(x_i,\lambda(y_i))$. It starts from the uniform distribution $D_1(i,y')=1/(mk')$ on pairs $(i,y')$. Given weak hypotheses $h_t$ and real weights $\alpha_t$, it updates
--   $$D_{t+1}(i,y')=\frac{D_t(i,y')\exp\big(-\alpha_t\lambda(y_i)[y']h_t(x_i,y')\big)}{Z_t},$$
--   where $Z_t$ is the normalization factor
--   $$Z_t=\sum_{i,y'}D_t(i,y')\exp\big(-\alpha_t\lambda(y_i)[y']h_t(x_i,y')\big).$$
--   Let $f(x,y')=\sum_t\alpha_th_t(x,y')$, and let $H(x)=\{y':f(x,y')>0\}$ be the sign of $f$.
--
--   The modified output hypotheses of AdaBoost.MO (Figure 3) are
--   $$H_1(x)=\arg\min_{y}|\lambda(y)\,\triangle\,H(x)|\quad\text{(Variant 1)},\qquad H_2(x)=\arg\min_y\sum_{y'\in\mathcal Y'}e^{-\lambda(y)[y']f(x,y')}\quad\text{(Variant 2)}.$$
--
--   **Statement.** Count a training mistake whenever some wrong label $\ell\ne y_i$ scores at least as well as $y_i$; this counts ties against the algorithm. Then:
--
--   1. The training error of Variant 1 is at most
--   $$\frac{2k'}{\rho}\prod_{t=1}^TZ_t.$$
--   2. The training error of Variant 2 is at most
--   $$\frac{k'}{\rho}\prod_{t=1}^TZ_t.$$
--
--   The bound measures the quality of the code by its minimum distance. For a random code, $\rho\approx k'/2$, and the leading coefficients approach $4$ and $2$, independently of the number of classes $k$.
--
--   **Formalization Note.** The data enter as finite families indexed by `Fin m`, `Fin k`, and `Fin k'`. The rounds of AdaBoost.MH are encoded by the recursion for $D_t$ and the definition of $Z_t$. The training error is the fraction of indices $i$ for which a wrong label scores at least as well as the true one.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 18-20, Section 8, Figure 3 (AdaBoost.MO), Theorem 5 and its proof, Eq. (20). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Chapter 9

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mo_training_error_bound (m k k' T : ℕ) (hm : 0 < m) (hk' : 0 < k') (y : Fin m → Fin k)
    (code : Fin k → Finset (Fin k')) (ρ : ℝ) (hρ : 0 < ρ)
    (hcode : ∀ l1 l2, l1 ≠ l2 → ρ ≤ (((code l1 \ code l2) ∪ (code l2 \ code l1)).card : ℝ))
    (α : ℕ → ℝ) (h : ℕ → Fin m → Fin k' → ℝ) (D : ℕ → Fin m → Fin k' → ℝ) (Z : ℕ → ℝ)
    (hD0 : ∀ i y', D 0 i y' = 1 / ((m : ℝ) * k'))
    (hZ : ∀ t, Z t = ∑ i, ∑ y', D t i y' *
      Real.exp (-(α t * (if y' ∈ code (y i) then 1 else -1) * h t i y')))
    (hD : ∀ t i y', D (t + 1) i y' = D t i y' *
      Real.exp (-(α t * (if y' ∈ code (y i) then 1 else -1) * h t i y')) / Z t) :
    let f : Fin m → Fin k' → ℝ := fun i y' => ∑ t ∈ range T, α t * h t i y'
    let H : Fin m → Finset (Fin k') := fun i => univ.filter (fun y' => 0 < f i y')
    ((univ.filter (fun i => ∃ l, l ≠ y i ∧
        ((H i \ code l) ∪ (code l \ H i)).card ≤
          ((H i \ code (y i)) ∪ (code (y i) \ H i)).card)).card : ℝ) / m ≤
        2 * k' / ρ * ∏ t ∈ range T, Z t ∧
    ((univ.filter (fun i => ∃ l, l ≠ y i ∧
        ∑ y', Real.exp (-((if y' ∈ code l then 1 else -1) * f i y')) ≤
          ∑ y', Real.exp (-((if y' ∈ code (y i) then 1 else -1) * f i y')))).card : ℝ) / m ≤
        k' / ρ * ∏ t ∈ range T, Z t := by sorry

end FoundationsML.MultiClass
