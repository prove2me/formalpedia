-- Prove2me | Theorems.hex_61.hex_f4.Thm_FoundationsML_ModelSelection_nonstrict_margin_loss_surrogate_sharpness
-- name    : FoundationsML.ModelSelection.nonstrict_margin_loss_surrogate_sharpness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:39:42.915196+00:00
-- url     : https://prove2.me/theorems/61f45943-5cd5-4587-b48c-b7416a014953
-- title:
--   No verbatim Theorem 4.7 for the loss $1_{yh\le0}$: a one-point counterexample
-- statement:
--   Theorem 4.7 has no verbatim counterpart for the loss $1_{yh(x)\le0}$ (sharpness for Exercise 4.4 (c)).
--
--   Let $X=\{\ast\}$ be a single point carrying the Dirac measure, let $\eta\equiv\tfrac12$ (so $h^*\equiv0$), let $\Phi(u)=\max(0,1+u)$ be the hinge loss, and let $h\equiv0$. Then:
--
--   1. $h$ minimizes the pointwise hinge loss: $L_\Phi(\ast,0)\le L_\Phi(\ast,u)$ for all $u$, so one may take $h^*_\Phi=h$;
--   2. the assumption of Theorem 4.7, $|h^*(x)|^s\le c^s[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))]$, holds for every $s\ge1$ and $c>0$;
--   3. for every $s\ge1$ and $c>0$,
--   $$2c\,\big[L_\Phi(h)-L^*_\Phi\big]^{1/s}=0<\tfrac12=R_{\le}(h)-R^*_{\le},$$
--   where $R_{\le}(h)=\mathbb E[\eta1_{h\le0}+(1-\eta)1_{h\ge0}]$ is the risk under the loss $1_{yh\le0}$ and $R^*_{\le}=\mathbb E[\min(\eta,1-\eta)]$ its Bayes error.
--
--   So the bound $R_{\le}(h)-R^*_{\le}\le2c[L_\Phi(h)-L^*_\Phi]^{1/s}$ fails for this loss, and the additional term $\mathbb P[h=0]$ in `nonstrict_margin_loss_surrogate_bound` cannot be removed. Here $\mathbb P[h=0]=1$, which covers the excess error $\tfrac12$.
--
--   **Formalization Note.** The objects are written as explicit lambda terms on `Unit` with `Measure.dirac ()`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.4 (c), p. 78; compared with Theorem 4.7, p. 76

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Sharpness for Exercise 4.4 (c) (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 78): with `η ≡ 1/2`, the hinge loss and `h ≡ 0` on a one-point space,
`h` is a Φ-minimizer and the assumption of Theorem 4.7 holds for all `s ≥ 1`, `c > 0`, yet the
excess error under the loss `1_{y h(x) ≤ 0}` (which is `1/2`) exceeds `2c (L_Φ(h) − L*_Φ)^{1/s} = 0`. -/
theorem nonstrict_margin_loss_surrogate_sharpness :
    (∀ (x : Unit) (u : ℝ),
      PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x 0 ≤
        PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x u) ∧
    (∀ s c : ℝ, 1 ≤ s → 0 < c → ∀ x : Unit,
      |BayesScore (fun _ : Unit => (1 / 2 : ℝ)) x| ^ s ≤
        c ^ s * (PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x 0 -
          PhiLossPointwise (fun _ : Unit => (1 / 2 : ℝ)) (fun t => max 0 (1 + t)) x 0)) ∧
    ∀ s c : ℝ, 1 ≤ s → 0 < c →
      2 * c * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 / 2 : ℝ))
          (fun t => max 0 (1 + t)) (fun _ => 0) -
        ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 / 2 : ℝ))
          (fun t => max 0 (1 + t)) (fun _ => 0)) ^ (1 / s) <
      (∫ x, ((fun _ : Unit => (1 / 2 : ℝ)) x * (if (fun _ : Unit => (0 : ℝ)) x ≤ 0 then (1 : ℝ) else 0) +
          (1 - (fun _ : Unit => (1 / 2 : ℝ)) x) *
            (if 0 ≤ (fun _ : Unit => (0 : ℝ)) x then (1 : ℝ) else 0)) ∂(Measure.dirac ())) -
        ∫ x, min ((fun _ : Unit => (1 / 2 : ℝ)) x) (1 - (fun _ : Unit => (1 / 2 : ℝ)) x)
          ∂(Measure.dirac ()) := by sorry

end FoundationsML.ModelSelection
