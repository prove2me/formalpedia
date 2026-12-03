-- Prove2me | Theorems.hex_60.hex_a1.Thm_AffineStorage_Ruin_eq_5_integrable
-- name    : AffineStorage.Ruin.eq_5_integrable
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:12:27.641095+00:00
-- url     : https://prove2.me/theorems/60a1e9bf-c9e9-5cfd-b4e6-b2a066610fa6
-- title:
--   Equation (5), with absolute convergence of the Laplace transforms
-- statement:
--   Let $\varrho(x)$ denote the ruin probability with initial capital $x$, let
--   $\varphi(\vartheta)=\int_0^\infty \vartheta e^{-\vartheta x}\varrho(x)\,dx$ be its Laplace
--   transform, and let $\mu>0$ be the Laplace parameter of the upward claim-size density. Then
--   $$\lambda_+\int_0^\infty\Big(\int_0^\infty \mu e^{-\mu y}\varrho(x+y)\,dy\Big)
--   \vartheta e^{-\vartheta x}\,dx
--   =\lambda_+\frac{\mu}{\mu-\vartheta}\varphi(\vartheta)
--    -\lambda_+\frac{\vartheta}{\mu-\vartheta}\varphi(\mu),\qquad \vartheta\neq\mu .$$
--
--   This is equation (5) of Boxma and Mandjes (2021), *Affine storage and insurance risk models*.
--   The statement adds the two regularity facts that make it true in Lean: the ruin probability must
--   be a.e. strongly measurable in the initial capital, and the ruin penalty must be a.e. bounded by
--   one. Both are supplied by the model's path properties; without absolute convergence of the two
--   Laplace integrals the identity is false, because Mathlib defines the integral of a
--   non-integrable function to be zero.
--
--   ## Formalization Note
--   `hind` is the a.e. bound on the indicator of the event that ruin occurs before level $s$; it
--   yields $0\le \varrho(x)\le 1$, hence the two absolutely convergent Laplace integrals.
-- source:
--   Boxma and Mandjes (2021), Affine storage and insurance risk models, equation (5); formalization adds the integrability hypotheses required by Mathlib integral conventions

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

/-- Equation (5) of Boxma-Mandjes (2021), with the two integrability/measurability facts
that the ruin model supplies. Mathlib sets the integral of a non-integrable function to zero,
so absolute convergence of the two Laplace transforms is essential: without it the displayed
identity is false (see `eq5_counterexample` in the proof development). -/
theorem eq_5_integrable (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑμ : ϑ ≠ P.μ)
    (hρmeas : AEStronglyMeasurable (rho B P) (volume.restrict (Set.Ioi (0 : ℝ))))
    (hind : ∀ z, 0 < z → ∀ s, ∀ᵐ ω ∂B.P,
      Set.indicator {ω | B.tau P z ω < ENNReal.ofReal s} (B.payoff P z) ω ≤ 1) :
    P.lamPlus * (∫ x in Set.Ioi 0,
        (∫ y in Set.Ioi 0, P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y))
          * (ϑ * Real.exp (-(ϑ * x))))
      = P.lamPlus * (P.μ / (P.μ - ϑ)) * phi B P ϑ
        - P.lamPlus * (ϑ / (P.μ - ϑ)) * phi B P P.μ := by sorry

end AffineStorage.Ruin
