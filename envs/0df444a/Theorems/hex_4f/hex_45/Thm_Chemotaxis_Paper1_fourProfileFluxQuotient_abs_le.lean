-- Prove2me | Theorems.hex_4f.hex_45.Thm_Chemotaxis_Paper1_fourProfileFluxQuotient_abs_le
-- name    : Chemotaxis.Paper1.fourProfileFluxQuotient_abs_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:58:21.053081+00:00
-- url     : https://prove2.me/theorems/4f45ba61-df37-55a4-a8bf-c3c4c4622949
-- title:
--   Conditional pointwise estimate for a four-profile chemotactic flux quotient
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be the sensitivity, logistic reaction, and signal production exponents, and let $\chi\in\mathbb R$ be the chemotactic coefficient. Only $m$ and $\gamma$ enter the estimate. Let $M,\beta,D\ge0$ and $h\in\mathbb R\setminus\{0\}$, where $M$ is a population bound, $\beta$ is a relative increment bound, $D$ is an absolute increment bound, and $h$ is the quotient denominator. Let $a_i,b_i$ for $i=1,2$ be real profiles on $\mathbb R$ with values in $[0,M]$. Require $a_2$ and $b_2$ to be continuous and bounded and $b_1,b_2$ to be strictly positive everywhere.
--
--   For a profile $f$, let $V_f$ denote the whole-line elliptic resolvent of $f^\gamma$ for the operator $1-\partial_x^2$. Write $g_f=V_f'$ for its spatial gradient and $J_f=f^mg_f$ for the physical chemotactic flux before multiplication by $\chi$. For every $x\in\mathbb R$ assume
--
--   $$
--   \left|\frac{b_2(x)-b_1(x)}h\right|\le D,\qquad \left|\frac{g_{b_2}(x)-g_{b_1}(x)}h\right|\le2M^\gamma.
--   $$
--
--   For every $x\in\mathbb R$ and every interpolation parameter $\tau\in[0,1]$, also assume
--
--   $$
--   \left|\frac{b_2(x)-b_1(x)}h\right|\le\beta\bigl(\tau b_2(x)+(1-\tau)b_1(x)\bigr).
--   $$
--
--   At a common spatial point, suppress the argument $x$ and define
--
--   $$
--   Q=\frac{(J_{a_2}-J_{b_2})-(J_{a_1}-J_{b_1})}{h},\qquad P=\frac{(a_2-b_2)-(a_1-b_1)}h,\qquad S=|a_1-b_1|+|a_2-b_2|,\qquad G=(g_{a_2}-g_{a_1})-(g_{b_2}-g_{b_1}).
--   $$
--
--   Thus $Q$ is the flux quotient, $P$ is the population perturbation quotient, $S$ is the sum of the perturbation magnitudes, and $G$ is the difference of the two signal gradient increments. Define the power coefficients by
--
--   $$
--   L=mM^{m-1},\qquad K=\begin{cases}m\beta M^{m-1}&m<2,\\m(m-1)M^{m-2}D&m\ge2.\end{cases}
--   $$
--
--   Conditional on the stated profile and increment assumptions, for every $x\in\mathbb R$ one has
--
--   $$
--   |Q|\le3M^\gamma L|P|+\bigl(3M^\gamma K+2M^\gamma L\bigr)S+LD|g_{a_2}-g_{b_2}|+M^m\left|\frac Gh\right|.
--   $$
--
--   The result separates pointwise control of the flux quotient into the population perturbation quotient, the sizes of the two perturbations, the second pair's signal gradient difference, and the quotient of the difference of signal gradient increments.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMatchedFluxDQ.lean, lines 35-285, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_93.hex_9e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedFluxDQ
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.fourProfileFluxQuotient_abs_le
    (p : CMParams) {M Brel DU h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU) (hh : h ≠ 0)
    {a2 b2 a1 b1 : ℝ → ℝ}
    (ha2 : IsCUnifBdd a2) (hb2 : IsCUnifBdd b2)
    (ha2_mem : ∀ x, a2 x ∈ Set.Icc (0 : ℝ) M)
    (hb2_mem : ∀ x, b2 x ∈ Set.Icc (0 : ℝ) M)
    (ha1_mem : ∀ x, a1 x ∈ Set.Icc (0 : ℝ) M)
    (hb1_mem : ∀ x, b1 x ∈ Set.Icc (0 : ℝ) M)
    (hb2pos : ∀ x, 0 < b2 x) (hb1pos : ∀ x, 0 < b1 x)
    (hbase : ∀ x, |(b2 x - b1 x) / h| ≤ DU)
    (hbase_resolver : ∀ x,
      |(deriv (frozenElliptic p b2) x -
        deriv (frozenElliptic p b1) x) / h| ≤ 2 * M ^ p.γ)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(b2 x - b1 x) / h| ≤
        Brel * (tau * b2 x + (1 - tau) * b1 x)) :
    ∀ x,
      |fourProfileFluxQuotient p h a2 b2 a1 b1 x| ≤
        (3 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) *
            |fourProfilePerturbationQuotient h a2 b2 a1 b1 x| +
        (3 * M ^ p.γ * fourProfilePowerLowerConstant p.m M Brel DU +
            2 * M ^ p.γ * fourProfilePowerLinearConstant p.m M) *
            fourProfilePerturbationSum a2 b2 a1 b1 x +
        (fourProfilePowerLinearConstant p.m M * DU) *
            |deriv (frozenElliptic p a2) x -
              deriv (frozenElliptic p b2) x| +
        M ^ p.m *
            |fourProfileResolverGradient p a2 a1 b2 b1 x / h| := by sorry
