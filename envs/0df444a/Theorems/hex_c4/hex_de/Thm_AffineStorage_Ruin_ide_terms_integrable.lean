-- Prove2me | Theorems.hex_c4.hex_de.Thm_AffineStorage_Ruin_ide_terms_integrable
-- name    : AffineStorage.Ruin.ide_terms_integrable
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T03:03:56.47638+00:00
-- url     : https://prove2.me/theorems/c4ded521-13c7-5a7e-a028-a4e67bb89acf
-- title:
--   The three integrands of the integro-differential equation (4) are integrable on their domains, given measurability and the unit bound on $\varrho$
-- statement:
--   The integro-differential equation (4) for the ruin function $\varrho$ at level $x>0$ contains
--   three integrals:
--
--   $$\int_0^x d(y)\,\varrho(x-y)\,dy,\qquad
--   \int_x^\infty d(y)\,e^{-\beta(y-x)}e^{-\gamma x}\,dy,\qquad
--   \int_0^\infty \mu e^{-\mu y}\,\varrho(x+y)\,dy .$$
--
--   This child records that each integrand is integrable on its domain, assuming the two regularity
--   facts the model supplies about $\varrho$: **measurability** of $\varrho$ on $(0,\infty)$ and the
--   **unit bound** $|\varrho(y)|\le 1$ for $y>0$ (which follows from $0\le\varrho\le 1$, itself a
--   consequence of the a.e. penalty estimate $\mathrm{payoff}\le 1$ and $\alpha,\beta,\gamma\ge 0$).
--   The proofs are pure measure theory: the first two integrands are dominated by the claim density
--   $d$ (integrable since $\int_0^\infty d=1$; the exponentials $e^{-\beta(y-x)},e^{-\gamma x}$ are
--   $\le 1$ because $\beta,\gamma,x\ge 0$), and the third by $\mu e^{-\mu y}$ (integrable since
--   $\mu>0$); measurability of each integrand follows from measurability of $d$, of $\varrho$ and of
--   the exponential function. Without these integrability facts the equation is not even well-defined
--   in Lean, where the Bochner integral of a non-integrable function is defined to be $0$.
--
--   ## Formalization Note
--   Hypotheses `hmeas : Measurable (rho B P)` and `hbdd : ∀ y > 0, |rho B P y| ≤ 1` are exactly the
--   outputs of the measurability/bound work program for the sibling leaf
--   `phi_infty_eq_rho_zero`; the child itself uses only `Params.Standing` (measurability,
--   nonnegativity and total mass of $d$; $\mu>0$; $\beta,\gamma\ge 0$) and Mathlib
--   (`IntegrableOn.mono'`, `MeasureTheory.integral` conventions, exponential integrability).
-- source:
--   Boxma & Mandjes (2021), Affine storage and insurance risk models, Math. Oper. Res. 46(4), §2.2 eq. (4), p. 1285 — child reduction of AffineStorage.Ruin.lemma_1

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology

namespace AffineStorage.Ruin

/-- Well-definedness of the three integrals appearing in the integro-differential equation (4)
for the ruin function: assuming `ϱ` is measurable and bounded by `1` on `(0,∞)` (the two facts
the model supplies — measurability from the joint-measurability layer, the bound from the a.e.
penalty estimate `payoff ≤ 1`), each integrand is integrable on its domain:
`d(y)ϱ(x-y)` on `(0,x]`, dominated by the claim density `d`;
`d(y) e^{-β(y-x)} e^{-γx}` on `(x,∞)`, also dominated by `d`;
`μ e^{-μy} ϱ(x+y)` on `(0,∞)`, dominated by the integrable exponential `μ e^{-μy}`. -/
theorem ide_terms_integrable (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (x : ℝ) (hx : 0 < x)
    (hmeas : Measurable (rho B P))
    (hbdd : ∀ y, 0 < y → |rho B P y| ≤ 1) :
    IntegrableOn (fun y => P.d y * rho B P (x - y)) (Set.Ioc 0 x) ∧
    IntegrableOn (fun y => P.d y * Real.exp (-(P.β * (y - x))) * Real.exp (-(P.γ * x)))
        (Set.Ioi x) ∧
    IntegrableOn (fun y => P.μ * Real.exp (-(P.μ * y)) * rho B P (x + y)) (Set.Ioi 0) := by sorry

end AffineStorage.Ruin
