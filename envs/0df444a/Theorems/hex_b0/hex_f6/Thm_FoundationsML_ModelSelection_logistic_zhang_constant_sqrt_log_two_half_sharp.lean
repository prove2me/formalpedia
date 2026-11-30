-- Prove2me | Theorems.hex_b0.hex_f6.Thm_FoundationsML_ModelSelection_logistic_zhang_constant_sqrt_log_two_half_sharp
-- name    : FoundationsML.ModelSelection.logistic_zhang_constant_sqrt_log_two_half_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:59:25.826135+00:00
-- url     : https://prove2.me/theorems/b0f6201c-03d2-5b5d-bea4-93ae03f7d7c3
-- title:
--   Logistic loss in Theorem 4.7: the optimal constant is $c=\sqrt{\ln 2/2}$, improving the book value $1/\sqrt2$
-- statement:
--   For the logistic loss, the optimal constant in Theorem 4.7 is $c=\sqrt{\ln 2/2}$, smaller than the book's $c=1/\sqrt2$.
--
--   Theorem 4.7 assumes that, for some $s\ge1$ and $c>0$, every $x$ satisfies
--   $$|h^*(x)|^s\le c^s\big(\Phi(0)-L_\Phi(x,h^*_\Phi(x))\big),\qquad(\star)$$
--   where $h^*(x)=\eta(x)-\frac12$, $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$, and $h^*_\Phi(x)$ minimizes $L_\Phi(x,\cdot)$. It concludes $R(h)-R^*\le2c\,(\mathcal L_\Phi(h)-\mathcal L^*_\Phi)^{1/s}$. On p. 77 the book lists the logistic loss $\Phi(u)=\log_2(1+e^u)$ with $s=2$ and $c=\frac1{\sqrt2}$. This theorem shows:
--
--   1. **Improved constant.** For every $\eta(x)\in[0,1]$ and every minimizer $u$ of $L_\Phi(x,\cdot)$, $$|\eta(x)-\tfrac12|^2\le\frac{\ln2}{2}\big(L_\Phi(x,0)-L_\Phi(x,u)\big),$$ i.e. $(\star)$ holds with $s=2$ and $c=\sqrt{\ln2/2}\approx0.589<\frac1{\sqrt2}\approx0.707$.
--   2. **Optimality.** For every $0\le c<\sqrt{\ln2/2}$ there are $\eta\in[0,1]$, arbitrarily close to $\frac12$, and a minimizer $u$ with $|\eta-\frac12|^2>c^2(L_\Phi(0)-L_\Phi(u))$.
--
--   Consequently the logistic-loss bound of Theorem 4.7 improves to
--   $$R(h)-R^*\le\sqrt{2\ln2}\,\big(\mathcal L_\Phi(h)-\mathcal L^*_\Phi\big)^{1/2},$$
--   with $\sqrt{2\ln2}\approx1.177$ in place of $\sqrt2\approx1.414$, and no better constant is obtainable from $(\star)$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76) and the list of losses with their constants s, c (p. 77)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore

namespace FoundationsML.ModelSelection

/-- The logistic loss satisfies the condition of Theorem 4.7 with `s = 2` and the sharper constant
`c = √(log 2 / 2) ≈ 0.589` instead of the book's `c = 1/√2` (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7 and p. 77), and this constant is optimal:
no `c < √(log 2 / 2)` works. -/
theorem logistic_zhang_constant_sqrt_log_two_half_sharp :
    (∀ {X : Type} (η : X → ℝ) (x : X), η x ∈ Set.Icc (0 : ℝ) 1 → ∀ u : ℝ,
      (∀ v, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u ≤
        PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x v) →
      |BayesScore η x| ^ (2 : ℝ) ≤ Real.sqrt (Real.log 2 / 2) ^ (2 : ℝ) *
        (PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x 0 -
          PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u)) ∧
    (∀ c : ℝ, 0 ≤ c → c < Real.sqrt (Real.log 2 / 2) → ∃ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ u : ℝ,
      (∀ v, PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () u ≤
        PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () v) ∧
      c ^ (2 : ℝ) *
        (PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () 0 -
          PhiLossPointwise (fun _ : Unit => η₀) (fun t => Real.logb 2 (1 + Real.exp t)) () u) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ)) := by sorry

end FoundationsML.ModelSelection
