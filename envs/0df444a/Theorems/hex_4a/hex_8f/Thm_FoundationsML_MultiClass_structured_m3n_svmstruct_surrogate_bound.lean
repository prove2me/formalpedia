-- Prove2me | Theorems.hex_4a.hex_8f.Thm_FoundationsML_MultiClass_structured_m3n_svmstruct_surrogate_bound
-- name    : FoundationsML.MultiClass.structured_m3n_svmstruct_surrogate_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:27.325179+00:00
-- url     : https://prove2.me/theorems/4a8f6df1-98e8-5c53-9654-234ca03fff3a
-- title:
--   M3N and SVMStruct penalties upper-bound the structured loss of the argmax predictor
-- statement:
--   This shows that the per-example penalties of the structured prediction algorithms M3N (9.22) and SVMStruct (9.23) are upper bounds on the structured loss incurred by the linear structured predictor (9.20).
--
--   Let $\mathcal Y$ be a finite label set with at least two elements and let $\Phi:\mathcal X\times\mathcal Y\to\mathbb R^N$ be a joint feature map. Let $L:\mathcal Y\times\mathcal Y\to\mathbb R$ be a loss with $L(y,y')\ge0$ and $L(y,y)=0$. Fix $w\in\mathbb R^N$, an example $(x_i,y_i)$, and a prediction
--   $$
--   h(x_i)=y'\in\operatorname*{argmax}_{y\in\mathcal Y}\; w\cdot\Phi(x_i,y).
--   $$
--   Then
--   $$
--   L(y_i,h(x_i))\le\max_{y\ne y_i}\max\big(0,\,L(y_i,y)-w\cdot[\Phi(x_i,y_i)-\Phi(x_i,y)]\big)
--   $$
--   and
--   $$
--   L(y_i,h(x_i))\le\max_{y\ne y_i}L(y_i,y)\max\big(0,\,1-w\cdot[\Phi(x_i,y_i)-\Phi(x_i,y)]\big).
--   $$
--
--   Summing over the sample, the objectives (9.22) and (9.23) without the regularizer upper-bound the empirical structured loss of $h$. This is the sense in which both algorithms, the additive and multiplicative ways of incorporating $L$ into the multi-class SVM objective (9.21), minimize a convex surrogate of the structured loss.
--
--   **Formalization Note** Feature vectors live in `EuclideanSpace ℝ (Fin N)` with the standard inner product; the maxima over $y\ne y_i$ are `Finset.sup'` over `Finset.univ.erase yi`, which is nonempty because $|\mathcal Y|\ge2$; ties in the argmax are allowed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5 (Structured prediction algorithms), eqs. (9.20), (9.22), (9.23), pp. 234-235

import Mathlib

namespace FoundationsML.MultiClass

theorem structured_m3n_svmstruct_surrogate_bound {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {N : ℕ}
    (Φ : X → Y → EuclideanSpace ℝ (Fin N)) (L : Y → Y → ℝ)
    (hL0 : ∀ y y', 0 ≤ L y y') (hLd : ∀ y, L y y = 0)
    (w : EuclideanSpace ℝ (Fin N)) (x : X) (yi : Y) (y' : Y)
    (hy' : ∀ y, inner ℝ w (Φ x y) ≤ inner ℝ w (Φ x y')) :
    L yi y' ≤ (Finset.univ.erase yi).sup' (Finset.univ_nontrivial.erase_nonempty) (fun y =>
      max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) ∧
    L yi y' ≤ (Finset.univ.erase yi).sup' (Finset.univ_nontrivial.erase_nonempty) (fun y =>
      L yi y * max 0 (1 - inner ℝ w (Φ x yi - Φ x y))) := by sorry

end FoundationsML.MultiClass
