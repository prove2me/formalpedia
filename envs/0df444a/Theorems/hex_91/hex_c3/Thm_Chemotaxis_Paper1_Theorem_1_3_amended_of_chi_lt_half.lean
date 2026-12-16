-- Prove2me | Theorems.hex_91.hex_c3.Thm_Chemotaxis_Paper1_Theorem_1_3_amended_of_chi_lt_half
-- name    : Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:10.942922+00:00
-- url     : https://prove2.me/theorems/91c30661-91c7-54ad-a1a4-77e50aad995b
-- title:
--   Corrected conditional uniqueness of chemotaxis traveling waves with a shared right-tail rate
-- statement:
--   Let $m,\alpha,\gamma,\chi$ be real parameters of a parabolic–elliptic chemotaxis system. The exponent $m$ governs the density factor in the chemotactic flux, $\alpha$ is the exponent in the logistic reaction, $\gamma$ is the exponent in the signal source, and $\chi$ is the chemotactic coefficient. Assume $m,\alpha,\gamma\ge 1$. Define
--   $$
--   \chi_* = \min\left\{1,\frac{2m+2\gamma}{m^2+m+2\gamma}\right\}.
--   $$
--   Assume either $\chi<0$ and $\alpha\le m+\gamma-1$, or $0\le\chi<\chi_*$ and $\alpha=m+\gamma-1$. In addition, assume either $\chi\le 0$ or $0<\chi<1/2$.
--
--   There exist a real-valued speed-threshold family $C$ on $\mathbb R$ and real constants $A,B\ge 0$ with the following properties.
--
--   1. There exist constants $K>0$ and $\delta>0$ such that for every real $\eta$ with $|\eta|<\delta$,
--   $$
--   \left|C(\eta)-(\gamma+\gamma^{-1})\right|\le K|\eta|^{1/6}.
--   $$
--   Here $\eta$ is the argument of the threshold family, while $C(\chi)$ is its value at the specified chemotactic coefficient.
--
--   2. The threshold satisfies both lower bounds
--   $$
--   1+|\chi|^{1/6}+\bigl(1+|\chi|^{1/6}\bigr)^{-1}\le C(\chi),\qquad A+2\sqrt{1+B}\le C(\chi).
--   $$
--   Let $w$ denote the fixed weight cap associated with the system parameters. For every real speed $c>C(\chi)$, define the smaller and larger roots of the quadratic $r^2-(c-A)r+1+B$ in the real weight variable $r$ by
--   $$
--   r_-(c)=\frac{c-A-\sqrt{(c-A)^2-4(1+B)}}{2},\qquad r_+(c)=\frac{c-A+\sqrt{(c-A)^2-4(1+B)}}{2}.
--   $$
--   At every such speed the cap satisfies $r_-(c)<w<r_+(c)$.
--
--   3. Conditional uniqueness holds at every real speed $c>C(\chi)$. Fix such a speed and any two pairs of real-valued profiles $(U_i,V_i)$ on $\mathbb R$, indexed by $i\in\{1,2\}$, where $U_i$ is the density and $V_i$ the chemical signal. Assume each pair is a traveling wave, so that $c>0$, $U_i(x)>0$ for every real traveling coordinate $x$, and
--   $$
--   U_i''+cU_i'-\chi(U_i^m V_i')'+U_i(1-U_i^\alpha)=0,\qquad V_i''-V_i+U_i^\gamma=0
--   $$
--   at every $x\in\mathbb R$. Primes denote derivatives with respect to $x$. Impose the limits
--   $$
--   \lim_{x\to-\infty}(U_i(x),V_i(x))=(1,1),\qquad \lim_{x\to+\infty}(U_i(x),V_i(x))=(0,0).
--   $$
--   Assume $U_i$ is continuous and differentiable everywhere, $U_i'$ is continuous and differentiable everywhere, and $U_i'(x)\to 0$ as $x\to-\infty$ and as $x\to+\infty$. Assume $V_i$ and $V_i'$ are differentiable everywhere. Define the density bound $M=1$ when $\chi\le 0$ and $M=(1-\chi)^{-1/\alpha}$ when $\chi>0$. For every $x\in\mathbb R$ assume $V_i(x)\ge 0$, $|V_i(x)|\le M^\gamma$, and $|V_i'(x)|\le M^\gamma$. With the exponential decay rate $\kappa(c)=(c-\sqrt{c^2-4})/2$, assume also that
--   $$
--   0<U_i(x)<\min\{M,e^{-\kappa(c)x}\}\qquad\text{for every }x\in\mathbb R.
--   $$
--   Finally, assume there exists a single real rate $\lambda$ with $r_-(c)<\lambda<1$ such that for both profiles,
--   $$
--   \lim_{x\to+\infty} e^{(\lambda-\kappa(c))x}\left(\frac{U_i(x)}{e^{-\kappa(c)x}}-1\right)=0.
--   $$
--   Then the two waves agree pointwise in both components,
--   $$
--   U_1(x)=U_2(x)\quad\text{and}\quad V_1(x)=V_2(x)\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The result supplies a speed threshold and the algebraic bounds for the corrected weight interval. Its uniqueness conclusion is conditional on the stated profile hypotheses and a common rate above the smaller perturbed root and below $1$. The fixed weight cap is constrained separately between the two perturbed roots. The theorem identifies profiles in the stated right-tail normalization and does not assert their existence.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.3, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/Theorem13ChiPosNatural.lean, lines 118-139, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.Theorem_1_3_amended_of_chi_lt_half
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hbranch : p.χ ≤ 0 ∨ (0 < p.χ ∧ p.χ < 1 / 2)) :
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
