-- Prove2me | Theorems.hex_53.hex_f8.Thm_FoundationsML_ModelSelection_logistic_loss_surrogate_condition
-- name    : FoundationsML.ModelSelection.logistic_loss_surrogate_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:17:58.935728+00:00
-- url     : https://prove2.me/theorems/53f8db16-fe08-4573-9942-751e081fbaf0
-- title:
--   Logistic loss satisfies Theorem 4.7's condition with $s=2$, $c=1/\sqrt2$
-- statement:
--   The logistic loss satisfies the hypothesis of Theorem 4.7 with $s=2$ and $c=1/\sqrt2$.
--
--   Let $\Phi(u)=\log_2(1+e^u)$. Fix a point $x$ with conditional label probability $\eta(x)\in[0,1]$, let $h^*(x)=\eta(x)-\tfrac12$, and let $u\in\mathbb R$ minimize the pointwise logistic loss
--   $$L_\Phi(x,v)=\eta(x)\log_2(1+e^{-v})+(1-\eta(x))\log_2(1+e^{v})$$
--   over $v\in\mathbb R$. Then
--   $$|h^*(x)|^2\le\Big(\frac1{\sqrt2}\Big)^2\Big[L_\Phi(x,0)-L_\Phi(x,u)\Big].$$
--
--   This is the third item of the list after Theorem 4.7 ("Logistic loss, where $\Phi(u)=\log_2(1+e^u)$, with $s=2$ and $c=1/\sqrt2$"). With Theorem 4.7, it bounds the excess classification error of any $h$ by $\sqrt2\,[L_\Phi(h)-L^*_\Phi]^{1/2}$ for logistic regression.
--
--   **Formalization Note.** The exponents are real powers (`rpow`), matching the hypothesis `hbound` of `convex_surrogate_bound_v2` with $s=2$, $c=1/\sqrt2$. A real minimizer exists exactly when $0<\eta(x)<1$. At $\eta(x)\in\{0,1\}$ the hypothesis on $u$ cannot hold and the statement is vacuous: those are the points where the book takes $h^*_\Phi(x)=\pm\infty$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, list after the proof of Theorem 4.7 (logistic loss, s = 2, c = 1/sqrt 2), p. 77

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- The logistic loss `Φ(u) = log₂(1 + exp u)` satisfies the assumption of Theorem 4.7 with
`s = 2` and `c = 1/√2` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, p. 77) at every point admitting a real minimizer `h*_Φ(x)` of the pointwise
Φ-loss. -/
theorem logistic_loss_surrogate_condition {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / Real.sqrt 2) ^ (2 : ℝ) *
      (PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x 0 -
        PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u) := by sorry

end FoundationsML.ModelSelection
