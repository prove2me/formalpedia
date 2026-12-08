-- Prove2me | Theorems.hex_b3.hex_ae.Thm_MFIrrev_Equilibrium_x_sq_comparison
-- name    : MFIrrev.Equilibrium.x_sq_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:57:55.651978+00:00
-- url     : https://prove2.me/theorems/b3aebc31-dc47-58a7-8abf-e1e2cd941972
-- title:
--   $E[V(X^I_s)^2]\le e^{2\delta h}E[V(X^I_{s+h})^2]$ for $\mathcal F_s$-measurable $V\ge0$
-- statement:
--   Work in the setting of Section 2, and let $I$ be a control: an $\mathbb F$-adapted, nonnegative, nondecreasing, right-continuous process. Let $X^I$ be the controlled capacity (2.4),
--
--   $$X^I_t=x\exp\Big(-\big(\delta t+\tfrac12\textstyle\int_0^t\sigma^2_{\varepsilon_u}du\big)+\int_0^t\sigma_{\varepsilon_u}dB_u+I_t\Big),\qquad t\ge0.$$
--
--   Then for all $s,h\ge0$ and every nonnegative $\mathcal F_s$-measurable random variable $V$,
--
--   $$E\big[V\,(X^I_s)^2\big]\le e^{2\delta h}\,E\big[V\,(X^I_{s+h})^2\big],$$
--
--   where both sides may be $+\infty$.
--
--   The inequality says that, conditionally on $\mathcal F_s$, the second moment of the capacity cannot drop faster than at rate $2\delta$: investment only increases $X^I$, and the uncontrolled relative change $Y_{s+h}/Y_s$ has conditional mean $e^{-\delta h}$. It yields finiteness of $E[(X^I_s)^2]$ for every $s$ from the integrability condition $E\int_0^\infty e^{-\rho t}(X^I_t)^2dt<\infty$ in the definition of admissible controls. It also compares left-endpoint Riemann sums of $(X^I)^2$ with its time integral. Both are used in the proof of the verification theorem.
--
--   **Formalization Note** Expectations are lower Lebesgue integrals of `ENNReal.ofReal` of the integrands, so no integrability hypothesis is needed. $\mathcal F_s$-measurability is `Measurable[S.ℱ s] V`, and `IsControl S I` is the class of controls of p. 6.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 2, eq. (2.4) (explicit form of X^I) and class of controls p. 6; used in Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27, to justify the expectations in the Itô–Meyer step

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem x_sq_comparison (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I) (s h : ℝ≥0)
    (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) :
    ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
        ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by sorry
end MFIrrev.Equilibrium
