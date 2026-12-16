-- Prove2me | Theorems.hex_6f.hex_12.Thm_Chemotaxis_Paper3_chiStrong1Formula_le_four_sqrt
-- name    : Chemotaxis.Paper3.chiStrong1Formula_le_four_sqrt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:10.227265+00:00
-- url     : https://prove2.me/theorems/6f127fda-42e4-5baf-852d-e810bdbb9859
-- title:
--   Square-root upper bound for an explicit sensitivity expression at the positive equilibrium
-- statement:
--   Let $\alpha,\gamma,\mu,\nu,a,b>0$, let $\beta\ge 0$ and let $m\ge 1$ be real parameters, and assume $2\gamma\le\alpha+1$. The parameters belong to the chemotaxis system with sensitivity $\chi_0$ and $u_t=\Delta u-\chi_0\nabla\!\cdot\!\bigl(u^{m}(1+v)^{-\beta}\nabla v\bigr)+u(a-bu^{\alpha})$, $0=\Delta v-\mu v+\nu u^{\gamma}$, whose positive constant equilibrium is $(u_*,v_*)$ with
--
--   $$
--   u_*=\Bigl(\frac ab\Bigr)^{1/\alpha},\qquad v_*=\frac{\nu}{\mu}\,u_*^{\,\gamma}.
--   $$
--
--   Define $\tilde\beta=\max\{\min\{1,\,2\beta-1\},\,0\}$. Define the constant $C_{\alpha,\gamma}$ by $C_{\alpha,\gamma}=\dfrac{(\alpha+1)^2}{4\alpha}$ if $\alpha<1$, by $C_{\alpha,\gamma}=1$ if $\alpha\ge 1$ and $\gamma\le 1$, and by $C_{\alpha,\gamma}=\dfrac{\gamma^2}{2\gamma-1}$ if $\alpha\ge 1$ and $\gamma>1$. Define the explicit expression
--
--   $$
--   \chi_1=\sqrt{\frac{16\,b\,\bigl(1+\tilde\beta\,v_*\bigr)\,\mu}{(2m-1)\,\nu^{2}\,C_{\alpha,\gamma}\,u_*^{\,2\gamma-\alpha+2m-2}}} .
--   $$
--
--   Then
--
--   $$
--   \chi_1\le \frac{(1+v_*)^{\beta}}{\nu\,\gamma\,u_*^{\,m+\gamma-1}}\cdot 4\sqrt{a\,\alpha\,\mu}.
--   $$
--
--   The hypotheses $m\ge 1$ and $2\gamma\le\alpha+1$ are used as stated, and the inequality is asserted only for the equilibrium $(u_*,v_*)$ above.
--
--   The result compares the explicit expression $\chi_1$ evaluated at the positive equilibrium with a closed-form upper bound, namely the factor $(1+v_*)^{\beta}/(\nu\gamma u_*^{m+\gamma-1})$ times $4\sqrt{a\alpha\mu}$. The bound is stated in terms of the parameters alone.
-- source:
--   Chemotaxis/Paper3/ThresholdOrdering.lean, lines 159-260, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2 (chiBeta)

theorem Chemotaxis.Paper3.chiStrong1Formula_le_four_sqrt
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) (hm : 1 ≤ p.m)
    (hαγ : 2 * p.γ ≤ p.α + 1) :
    chiStrong1Formula p (positiveEquilibrium p hab).1 (positiveEquilibrium p hab).2 ≤
      ((1 + (positiveEquilibrium p hab).2) ^ p.β /
          (p.ν * p.γ * (positiveEquilibrium p hab).1 ^ (p.m + p.γ - 1))) *
        (4 * Real.sqrt (p.a * p.α * p.μ)) := by sorry
