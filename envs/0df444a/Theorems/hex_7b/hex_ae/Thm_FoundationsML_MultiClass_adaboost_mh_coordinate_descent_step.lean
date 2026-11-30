-- Prove2me | Theorems.hex_7b.hex_ae.Thm_FoundationsML_MultiClass_adaboost_mh_coordinate_descent_step
-- name    : FoundationsML.MultiClass.adaboost_mh_coordinate_descent_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:22:09.824944+00:00
-- url     : https://prove2.me/theorems/7bae525a-df41-492b-943f-3863e05dd843
-- title:
--   AdaBoost.MH is coordinate descent on (9.13): step $\frac12\log\frac{1-\epsilon}{\epsilon}$, decrease factor $Z=2\sqrt{\epsilon(1-\epsilon)}$
-- statement:
--   This shows that AdaBoost.MH (Figure 9.1) is coordinate descent applied to the objective $F$ of (9.13). The step size $\bar\alpha_t=\frac12\log\frac{1-\epsilon_t}{\epsilon_t}$ is the exact line-search step, and the normalization factor $Z_t=2\sqrt{\epsilon_t(1-\epsilon_t)}$ is the factor by which $F$ decreases.
--
--   Let $S=(x_1,\dots,x_m)$ with multi-labels $y_i\in\{-1,+1\}^k$, and let $h_1,\dots,h_N:\mathcal X\times[k]\to\{-1,+1\}$. For $\alpha\in\mathbb R^N$ put $f=\sum_j\alpha_jh_j$ and
--   $$
--   F(\alpha)=\sum_{i=1}^m\sum_{l=1}^k e^{-y_i[l]f(x_i,l)} .
--   $$
--   Fix a coordinate $j_0$, with coordinate vector $e_{j_0}$, and write $w_{il}=e^{-y_i[l]f(x_i,l)}$. Split $F(\alpha)$ into the weight $W_c$ of the pairs that $h_{j_0}$ classifies correctly ($y_i[l]h_{j_0}(x_i,l)=1$) and the weight $W_e$ of the misclassified pairs ($y_i[l]h_{j_0}(x_i,l)=-1$). Then:
--
--   1. $F(\alpha+\eta e_{j_0})=W_c\,e^{-\eta}+W_e\,e^{\eta}$ for all $\eta\in\mathbb R$, and $F(\alpha)=W_c+W_e$;
--   2. if $W_c,W_e>0$, the step $\eta^\star=\frac12\log\frac{W_c}{W_e}$ satisfies
--   $$
--   F(\alpha+\eta^\star e_{j_0})=2\sqrt{W_cW_e}=F(\alpha)\cdot2\sqrt{\epsilon(1-\epsilon)},\qquad \epsilon=\frac{W_e}{F(\alpha)},
--   $$
--   and it minimizes $F$ along the line: $F(\alpha+\eta^\star e_{j_0})\le F(\alpha+\eta e_{j_0})$ for all $\eta$.
--
--   Since $D(i,l)=w_{il}/F(\alpha)$ is the distribution maintained by AdaBoost.MH, $\epsilon$ is its weighted error $\mathbb P_{(i,l)\sim D}[h_{j_0}(x_i,l)\ne y_i[l]]$. Hence $\eta^\star=\frac12\log\frac{1-\epsilon}{\epsilon}$ is exactly line 6 of Figure 9.1, and the factor $2\sqrt{\epsilon(1-\epsilon)}$ is exactly $Z_t$ of line 7.
--
--   **Formalization Note** Labels are Booleans, with $y_i[l]=+1$ for `true` and $-1$ for `false`. Coordinate vectors are `Pi.single j0 1`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.2, objective (9.13) (p. 222) and Figure 9.1 lines 5-7 (p. 223)

import Mathlib

namespace FoundationsML.MultiClass

theorem adaboost_mh_coordinate_descent_step {X : Type*} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ) (j0 : Fin N) :
    (∀ η : ℝ, (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) =
      (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) * Real.exp (-η) + (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) * Real.exp η) ∧
    (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) = (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) + (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) ∧
    (0 < (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) → 0 < (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) →
      (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) = 2 * Real.sqrt ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) * (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0))) ∧
      (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) = (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) * (2 * Real.sqrt (((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) * (1 - ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))))) ∧
      ∀ η : ℝ, (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) ≤ (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l))))) := by sorry

end FoundationsML.MultiClass
