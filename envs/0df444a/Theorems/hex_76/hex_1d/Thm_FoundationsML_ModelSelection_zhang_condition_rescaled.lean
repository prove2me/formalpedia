-- Prove2me | Theorems.hex_76.hex_1d.Thm_FoundationsML_ModelSelection_zhang_condition_rescaled
-- name    : FoundationsML.ModelSelection.zhang_condition_rescaled
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:48:52.710196+00:00
-- url     : https://prove2.me/theorems/761d4218-686f-59fe-b0bc-697768d1c94e
-- title:
--   $|h^*|^s\le c^s[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi)]\Rightarrow|2\eta-1|^s\le(2c)^s[\Phi(0)-L_\Phi(x,h^*_\Phi)]$
-- statement:
--   Rescaling the assumption of Theorem 4.7 (the step marked "(assumption)" in its proof).
--
--   Let $\Phi:\mathbb R\to\mathbb R$, $\eta:X\to\mathbb R$, $h^*(x)=\eta(x)-\frac12$ the Bayes scoring function, $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$, and $h^*_\Phi:X\to\mathbb R$. Let $s\in\mathbb R$ and $c>0$. If at a point $x$
--   $$|h^*(x)|^s\le c^s\big[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))\big],$$
--   then
--   $$|2\eta(x)-1|^s\le(2c)^s\big[\Phi(0)-L_\Phi(x,h^*_\Phi(x))\big].$$
--
--   Theorem 4.7 assumes the first inequality at every $x$. Its proof uses the second form, inside the expectation over the disagreement event, after the Jensen step. The identities behind it are $L_\Phi(x,0)=\eta(x)\Phi(0)+(1-\eta(x))\Phi(0)=\Phi(0)$ and $|2\eta(x)-1|=2|h^*(x)|$.
--
--   **Formalization Note.** Powers are real powers (`rpow`) of nonnegative bases.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Theorem 4.7 and its proof, p. 77, step marked '(assumption)'

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- The "(assumption)" step in the proof of Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 77): the hypothesis
`|h*(x)|^s ≤ c^s [L_Φ(x,0) − L_Φ(x,h*_Φ(x))]` of Theorem 4.7 rescales to
`|2η(x) − 1|^s ≤ (2c)^s [Φ(0) − L_Φ(x,h*_Φ(x))]`, using `L_Φ(x,0) = Φ(0)` and `|2η − 1| = 2|h*|`. -/
theorem zhang_condition_rescaled {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦ : X → ℝ) (s c : ℝ)
    (hc : 0 < c) (x : X)
    (hassm : |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦ x))) :
    |2 * η x - 1| ^ s ≤ (2 * c) ^ s * (Φ 0 - PhiLossPointwise η Φ x (hΦ x)) := by sorry

end FoundationsML.ModelSelection
