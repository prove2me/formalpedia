-- Prove2me | Theorems.hex_b7.hex_ab.Thm_FoundationsML_MultiClass_adaboost_alt_coordinate_step_guarantee
-- name    : FoundationsML.MultiClass.adaboost_alt_coordinate_step_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:59:10.854017+00:00
-- url     : https://prove2.me/theorems/b7ab780d-2f45-4493-87eb-3b16e7e4f1d1
-- title:
--   Coordinate descent on $G$ (Ex. 9.3): one step multiplies $G$ by at most $\sqrt{1-r^2}$
-- statement:
--   This gives a per-round performance guarantee for coordinate descent on the alternative boosting objective $G$ of Exercise 9.3.
--
--   Let $S=(x_1,\dots,x_m)$ with $m\ge1$, multi-labels $y_i\in\{-1,+1\}^k$ with $k\ge1$, and base hypotheses $h_1,\dots,h_N:\mathcal X\times[k]\to[-1,1]$. For $\alpha\in\mathbb R^N$ let
--   $$
--   G(\alpha)=\sum_{i=1}^m\exp\Big(-\frac1k\sum_{l=1}^ky_i[l]\sum_{j=1}^N\alpha_jh_j(x_i,l)\Big)
--   $$
--   be the objective (9.25). Fix a coordinate $j_0$, with coordinate vector $e_{j_0}$, and let $D(i)=w_i/G(\alpha)$ with $w_i$ the $i$-th term of $G(\alpha)$. Write $u_i=\frac1k\sum_ly_i[l]h_{j_0}(x_i,l)\in[-1,1]$ for the label-averaged margin of $h_{j_0}$ at $x_i$, and $r=\sum_iD(i)\,u_i$ for its $D$-weighted edge. If $-1<r<1$, then the step
--   $$
--   \eta^\star=\frac12\log\frac{1+r}{1-r}
--   $$
--   satisfies
--   $$
--   G(\alpha+\eta^\star e_{j_0})\le\sqrt{1-r^2}\;G(\alpha).
--   $$
--
--   Iterating, coordinate descent on $G$ that selects coordinates with edges $r_1,\dots,r_T$ reaches $G\le m\prod_{t=1}^T\sqrt{1-r_t^2}\le m\,e^{-\frac12\sum_tr_t^2}$. By [`adaboost_alt_objective_props`](p2m:theorem/ef1f0f8e-6e92-549e-b5e6-c20d69a1580d), $G$ upper-bounds the number of training points with non-positive average margin, so this is a training-error guarantee of the kind the exercise asks for.
--
--   **Formalization Note** Labels are Booleans ($+1$ for `true`), coordinate vectors are `Pi.single j0 1`, and $r$ is written out explicitly as the ratio of the two sums.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.3, objective (9.25), p. 237

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_alt_coordinate_step_guarantee {X : Type*} (k m N : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, -1 ≤ h j z ∧ h j z ≤ 1) (α : Fin N → ℝ) (j0 : Fin N)
    (hr : -1 < ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) ∧ ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) < 1) :
    (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((1 + ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))) / (1 - ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) ≤ Real.sqrt (1 - ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) ^ 2) * (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) := by sorry

end FoundationsML.MultiClass
