-- Prove2me | Theorems.hex_69.hex_11.Thm_FoundationsML_MultiClass_adaboost_mr_coordinate_descent_step
-- name    : FoundationsML.MultiClass.adaboost_mr_coordinate_descent_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:29.224452+00:00
-- url     : https://prove2.me/theorems/691137ce-eccd-4a82-8c20-cfe69a8b4713
-- title:
--   AdaBoost.MR coordinate descent: step $\eta^\star=\frac14\log(W_+/W_-)$ decreases $F$ by $(\sqrt{W_+}-\sqrt{W_-})^2$
-- statement:
--   This is the coordinate-descent step that defines AdaBoost.MR in Exercise 9.4(c).
--
--   Let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a mono-label sample with $y_i\in[k]$, and let $h_1,\dots,h_N:\mathcal X\times[k]\to\{-1,+1\}$ be base hypotheses. For $\bar\alpha\in\mathbb R^N$ put $f=\sum_j\bar\alpha_jh_j$, and let $F$ be the objective (9.26):
--   $$
--   F(\bar\alpha)=\sum_{i=1}^m\sum_{l\ne y_i}e^{-(f(x_i,y_i)-f(x_i,l))}.
--   $$
--   Fix a coordinate $j_0$, and write $w_{il}=e^{-(f(x_i,y_i)-f(x_i,l))}$ for the current weight of the pair $(i,l)$, $l\ne y_i$. Let $\Delta_{il}=h_{j_0}(x_i,y_i)-h_{j_0}(x_i,l)\in\{-2,0,2\}$, and define
--   $$
--   W_+=\sum_{\Delta_{il}=2}w_{il},\qquad W_-=\sum_{\Delta_{il}=-2}w_{il}.
--   $$
--   Assume $W_+,W_->0$, and let $e_{j_0}$ denote the $j_0$-th coordinate vector. Then:
--
--   1. along coordinate $j_0$ the objective is
--   $$
--   F(\bar\alpha+\eta e_{j_0})=F(\bar\alpha)+W_+(e^{-2\eta}-1)+W_-(e^{2\eta}-1)\qquad(\eta\in\mathbb R);
--   $$
--   2. the exact line-search step is $\eta^\star=\frac14\log\frac{W_+}{W_-}$: it attains
--   $$
--   F(\bar\alpha+\eta^\star e_{j_0})=F(\bar\alpha)-\big(\sqrt{W_+}-\sqrt{W_-}\big)^2,
--   $$
--   and this is the minimum of $F$ along the line, i.e. $F(\bar\alpha)-(\sqrt{W_+}-\sqrt{W_-})^2\le F(\bar\alpha+\eta e_{j_0})$ for every $\eta$.
--
--   This is the computation behind the AdaBoost.MR pseudocode of Exercise 9.4(c). The weights $w_{il}$ normalized by $F(\bar\alpha)$ form the distribution over pairs $(i,l)$ that the algorithm maintains, and the step $\eta^\star$ is the RankBoost step for pairs $(x_i,y_i)\succ(x_i,l)$. The factor $\frac14$ instead of $\frac12$ reflects that the base hypotheses take values in $\{-1,+1\}$, so that differences lie in $\{-2,0,2\}$.
--
--   **Formalization Note** Coordinate vectors are written with `Pi.single j0 1`, and the inner sum over $l\ne y_i$ ranges over `Finset.univ.erase (S i).2`. $W_\pm$ are written out explicitly in the statement.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.4(c), objective (9.26), p. 238

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_mr_coordinate_descent_step {X : Type*} (k m N : ℕ)
    (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ) (j0 : Fin N)
    (hWp : 0 < ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
        (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0))
    (hWm : 0 < ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
        (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)) :
    (∀ η : ℝ, (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) =
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) +
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
          (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) *
        (Real.exp (-2 * η) - 1) +
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
          (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)) *
        (Real.exp (2 * η) - 1)) ∧
    ∀ η : ℝ,
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + ((1 / 4) * Real.log
            ((∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) /
             (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)))) *
              (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + ((1 / 4) * Real.log
            ((∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) /
             (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)))) *
              (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) =
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) -
        (Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) -
         Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0))) ^ 2 ∧
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) -
        (Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) -
         Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0))) ^ 2 ≤
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) := by sorry

end FoundationsML.MultiClass
