-- Prove2me | Theorems.hex_50.hex_be.Thm_FoundationsML_MultiClass_empirical_margin_loss_le_exp_objective
-- name    : FoundationsML.MultiClass.empirical_margin_loss_le_exp_objective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:28:39.876317+00:00
-- url     : https://prove2.me/theorems/50bee281-90fd-5251-914b-9b13ac304019
-- title:
--   Empirical margin loss $\le \frac{e^\rho}{m}\times$ AdaBoost.MR objective
-- statement:
--   The empirical multi-class margin loss of any scoring function is bounded by an exponential (AdaBoost.MR-type) objective inflated by $e^\rho$. This is the margin version of Exercise 9.4(b), used to derive margin bounds for AdaBoost.MR (Exercise 9.4(d)).
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, let $g:\mathcal X\times\mathcal Y\to\mathbb R$ be a scoring function, $f:\mathcal X\to\mathcal Y$ a labeling, $S=(x_1,\dots,x_m)$ a sample, and $\rho>0$. With $\Phi_\rho$ the $\rho$-margin loss and $\rho_g(x,y)=g(x,y)-\max_{y'\ne y}g(x,y')$ the margin, write $\widehat R_{S,\rho}(g)=\frac1m\sum_{i=1}^m\Phi_\rho(\rho_g(x_i,f(x_i)))$. Then
--   $$
--   \widehat R_{S,\rho}(g)\le\frac{e^{\rho}}{m}\sum_{i=1}^m\sum_{l\ne f(x_i)}e^{-(g(x_i,f(x_i))-g(x_i,l))}.
--   $$
--
--   The right-hand side is $\frac{e^\rho}{m}F$ for the AdaBoost.MR objective $F$ of (9.26) evaluated at $g$. Together with a margin bound such as Theorem 9.2, this shows that driving $F$ down controls the generalization error.
--
--   **Formalization Note** $\widehat R_{S,\rho}$ is `EmpiricalMarginLoss`, with the maximum over exactly the labels $y'\ne y$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.4(b),(d), p. 238, objective (9.26); margin loss of Section 9.2, p. 216

import Mathlib
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2

namespace FoundationsML.MultiClass

theorem empirical_margin_loss_le_exp_objective {X : Type*} (k m : ℕ) (hk : 2 ≤ k)
    (ρ : ℝ) (hρ : 0 < ρ) (S : Fin m → X) (f : X → Fin k) (g : X × Fin k → ℝ) :
    EmpiricalMarginLoss ρ S f g ≤
      (Real.exp ρ / (m : ℝ)) * ∑ i, ∑ l ∈ Finset.univ.erase (f (S i)),
        Real.exp (-(g (S i, f (S i)) - g (S i, l))) := by sorry

end FoundationsML.MultiClass
