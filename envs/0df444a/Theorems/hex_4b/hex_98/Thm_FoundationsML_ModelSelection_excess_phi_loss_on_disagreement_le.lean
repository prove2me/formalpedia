-- Prove2me | Theorems.hex_4b.hex_98.Thm_FoundationsML_ModelSelection_excess_phi_loss_on_disagreement_le
-- name    : FoundationsML.ModelSelection.excess_phi_loss_on_disagreement_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:35:49.517621+00:00
-- url     : https://prove2.me/theorems/4b988d52-694c-5baa-ab43-127f185208e6
-- title:
--   $\mathbb E[(L_\Phi(x,h)-L_\Phi(x,h^*_\Phi))1_{hh^*\le0}]\le\mathcal L_\Phi(h)-\mathcal L^*_\Phi$
-- statement:
--   Dropping the disagreement indicator in the excess $\Phi$-loss (last step of the proof of Theorem 4.7).
--
--   Let $D_X$ be a measure on a measurable space $X$, $\eta:X\to\mathbb R$, $\Phi:\mathbb R\to\mathbb R$, $h^*(x)=\eta(x)-\frac12$ the Bayes scoring function, and $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$. Let $h^*_\Phi:X\to\mathbb R$ minimize $L_\Phi(x,\cdot)$ at every $x$, and let $h:X\to\mathbb R$ be such that $x\mapsto L_\Phi(x,h(x))$ and $x\mapsto L_\Phi(x,h^*_\Phi(x))$ are integrable. Then
--   $$\mathbb E_{x\sim D_X}\Big[\big(L_\Phi(x,h(x))-L_\Phi(x,h^*_\Phi(x))\big)1_{h(x)h^*(x)\le0}\Big]\le\mathbb E_{x\sim D_X}\big[L_\Phi(x,h(x))\big]-\mathbb E_{x\sim D_X}\big[L_\Phi(x,h^*_\Phi(x))\big]=\mathcal L_\Phi(h)-\mathcal L^*_\Phi.$$
--
--   This is the final inequality in the chain proving Theorem 4.7: the pointwise excess loss is nonnegative because $h^*_\Phi(x)$ is a minimizer, so removing the indicator of the disagreement event can only increase the expectation. It yields $R(h)-R^*\le2c\,[\mathcal L_\Phi(h)-\mathcal L^*_\Phi]^{1/s}$.
--
--   **Formalization Note.** No measurability of $h$, $\eta$ or the disagreement event is needed: the left-hand integrand is nonnegative and dominated by an integrable function, and if it is not integrable its Bochner integral is $0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Theorem 4.7, p. 77, last inequality of the displayed chain

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The last inequality in the proof of Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 77): if `h*_Φ` minimizes `L_Φ(x,·)` at every
`x`, then restricting the excess pointwise Φ-loss to the disagreement event `h(x) h*(x) ≤ 0`
can only decrease its expectation:
`E[(L_Φ(x,h(x)) − L_Φ(x,h*_Φ(x))) 1_{h(x)h*(x) ≤ 0}] ≤ L_Φ(h) − L*_Φ`. -/
theorem excess_phi_loss_on_disagreement_le {X : Type*} [MeasurableSpace X] (DX : Measure X) (η : X → ℝ) (Φ : ℝ → ℝ)
    (h hΦ : X → ℝ) (hmin : ∀ x v, PhiLossPointwise η Φ x (hΦ x) ≤ PhiLossPointwise η Φ x v)
    (hint : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX)
    (hintΦ : Integrable (fun x => PhiLossPointwise η Φ x (hΦ x)) DX) :
    ∫ x, (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦ x)) *
        (if h x * BayesScore η x ≤ 0 then (1 : ℝ) else 0) ∂DX ≤
      ∫ x, PhiLossPointwise η Φ x (h x) ∂DX - ∫ x, PhiLossPointwise η Φ x (hΦ x) ∂DX := by sorry

end FoundationsML.ModelSelection
