-- Prove2me | Theorems.hex_8e.hex_98.Thm_Chemotaxis_Paper1_Theorem_1_3_amended_chi_nonpos
-- name    : Chemotaxis.Paper1.Theorem_1_3_amended_chi_nonpos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:08.860647+00:00
-- url     : https://prove2.me/theorems/8e985786-30ef-5749-b795-92d98ef8adf6
-- title:
--   Conditional uniqueness of normalized chemotaxis traveling waves for nonpositive sensitivity
-- statement:
--   Fix real exponents $m,\alpha,\gamma\ge 1$ for the chemotactic flux, population growth, and signal production, respectively. Let $\chi\le 0$ be the chemotactic sensitivity. Assume either $\chi<0$ and $\alpha\le m+\gamma-1$, or $\chi=0$ and $\alpha=m+\gamma-1$. For these fixed parameters there exist a speed threshold family $C\colon\mathbb R\to\mathbb R$ and nonnegative real constants $A$ and $B$ with the following properties.
--
--   1. There exist constants $K>0$ and $\delta>0$ such that for every real sensitivity argument $s$ with $|s|<\delta$,
--   $$
--   |C(s)-(\gamma+\gamma^{-1})|\le K|s|^{1/6}.
--   $$
--   Here $\gamma^{-1}$ denotes the reciprocal of $\gamma$. The estimate applies to arguments of either sign.
--
--   2. The threshold at the fixed sensitivity satisfies
--   $$
--   C(\chi)\ge\max\left\{1+|\chi|^{1/6}+(1+|\chi|^{1/6})^{-1},\ A+2\sqrt{1+B}\right\}.
--   $$
--   For every real speed $c>C(\chi)$, the parameter-dependent stability weight cap $W$ lies strictly between the two roots $r_-(c)$ and $r_+(c)$ of the quadratic in the real weight variable $r$, given by $r^2-(c-A)r+1+B$. Thus $r_-(c)<W<r_+(c)$, where
--   $$
--   r_{\pm}(c)=\frac{c-A\pm\sqrt{(c-A)^2-4(1+B)}}{2}.
--   $$
--
--   3. For every real speed $c>C(\chi)$, consider any two pairs $(U_i,V_i)$ with $i\in\{1,2\}$, where $U_i\colon\mathbb R\to\mathbb R$ is the population profile and $V_i\colon\mathbb R\to\mathbb R$ is the signal profile. Each pair must be a traveling wave of positive speed $c$ satisfying, at every traveling coordinate $x\in\mathbb R$,
--   $$
--   U_i''+cU_i'-\chi(U_i^mV_i')'+U_i(1-U_i^\alpha)=0,\qquad V_i''-V_i+U_i^\gamma=0.
--   $$
--   Primes denote derivatives with respect to $x$. Each pair tends to $(1,1)$ as $x\to-\infty$ and to $(0,0)$ as $x\to+\infty$. Each $U_i$ is continuous and differentiable everywhere, its derivative is continuous and differentiable everywhere, and $U_i'(x)$ tends to zero at both infinities. Each $V_i$ and its derivative are differentiable everywhere, with $V_i(x)\ge 0$, $|V_i(x)|\le 1$, and $|V_i'(x)|\le 1$ for every $x$. Both population profiles must satisfy the strict global bound $0<U_i(x)<\min\{1,e^{-\kappa(c)x}\}$ for every $x$, where $\kappa(c)=(c-\sqrt{c^2-4})/2$ is the reference exponential decay rate.
--
--   The uniqueness conclusion is conditional on the existence of a single real exponent $\eta$ shared by the two profiles. For pairs satisfying the preceding hypotheses, the main implication is
--   $$
--   \left[\exists\eta\in\mathbb R\quad r_-(c)<\eta<1\quad\text{and}\quad\lim_{x\to+\infty}e^{(\eta-\kappa(c))x}\left(\frac{U_i(x)}{e^{-\kappa(c)x}}-1\right)=0\quad\text{for both }i=1,2\right]\Longrightarrow\left[U_1(x)=U_2(x)\text{ and }V_1(x)=V_2(x)\text{ for every }x\in\mathbb R\right].
--   $$
--
--   The corrected result is a pointwise uniqueness criterion for waves at the same speed with the prescribed right-tail normalization. It explicitly restricts the comparison to regular waves and uses the smaller perturbed quadratic root as the strict lower endpoint for the common tail exponent. It does not assert the existence of waves.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.3, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/Theorem13ChiNonposNatural.lean, lines 51-144, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.Theorem_1_3_amended_chi_nonpos
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ ≤ 0) :
    ∃ cStarStar : ℝ → ℝ, ∃ budget : WaveStabilityBudget p cStarStar,
      StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
      stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
      ∀ c : ℝ, cStarStar p.χ < c →
      ∀ U₁ V₁ U₂ V₂ : ℝ → ℝ,
        IsTravelingWave p c U₁ V₁ →
        TravelingWaveRegularity p c U₁ V₁ →
        IsTravelingWave p c U₂ V₂ →
        TravelingWaveRegularity p c U₂ V₂ →
        HasStrictWaveUpperTailBound p c U₁ →
        HasStrictWaveUpperTailBound p c U₂ →
        (∃ κ₁, weightRootMinus c budget.A budget.B < κ₁ ∧ κ₁ < 1 ∧
          HasWaveRightTailAsymptotic c κ₁ U₁ ∧
          HasWaveRightTailAsymptotic c κ₁ U₂) →
        (∀ x, U₁ x = U₂ x) ∧ (∀ x, V₁ x = V₂ x) := by sorry
