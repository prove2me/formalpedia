-- Prove2me | Theorems.hex_7f.hex_c8.Thm_FoundationsML_MultiClass_adaboost_mr_error_le_objective_printed
-- name    : FoundationsML.MultiClass.adaboost_mr_error_le_objective_printed
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:55.63945+00:00
-- url     : https://prove2.me/theorems/7fc863c9-21f6-5bdc-9379-4a5ac0fdbd20
-- title:
--   Exercise 9.4(b) as printed (false)
-- statement:
--   This is Exercise 9.4(b) exactly as printed (with the indicator read as $1_{\rho_{f_N}(x_i,y_i)\le0}$). **It is false**, and it is published so that its disproof can be recorded.
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, $S=((x_1,y_1),\dots,(x_m,y_m))$ with $m\ge1$, base hypotheses $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\{-1,+1\}$ with $N\ge1$, and $\bar\alpha\in\mathbb R^N$. With $f_N=\sum_j\bar\alpha_jh_j$, margin $\rho_{f_N}$, and the AdaBoost.MR objective $F$ of (9.26), the exercise asks to show
--   $$
--   \frac1m\sum_{i=1}^m1_{\rho_{f_N}(x_i,y_i)\le0}\le\frac1{k-1}\,F(\bar\alpha).
--   $$
--
--   A counterexample has $m=1$, $k=3$, $N=1$, $\bar\alpha_1=1$, and $h_1(x_1,1)=h_1(x_1,2)=1$, $h_1(x_1,3)=-1$ with $y_1=1$. The margin is $0$, so the left side is $1$, while the right side is $\frac12(1+e^{-2})<1$. The correct bound, with $\frac1m$ in place of $\frac1{k-1}$, is `adaboost_mr_error_le_objective`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.4(b), p. 238, objective (9.26)

import Mathlib
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2

namespace FoundationsML.MultiClass

theorem adaboost_mr_error_le_objective_printed {X : Type} (k m N : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hN : 1 ≤ N) (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ)
    (hpm : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ) :
    (1 / (m : ℝ)) * ∑ i, (if MarginFunction (fun z => ∑ j, α j * h j z) (S i).1 (S i).2 ≤ 0
      then (1 : ℝ) else 0) ≤
    (1 / ((k : ℝ) - 1)) * ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) := by sorry

end FoundationsML.MultiClass
