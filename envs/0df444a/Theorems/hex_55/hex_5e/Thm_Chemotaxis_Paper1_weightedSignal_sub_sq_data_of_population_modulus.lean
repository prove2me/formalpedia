-- Prove2me | Theorems.hex_55.hex_5e.Thm_Chemotaxis_Paper1_weightedSignal_sub_sq_data_of_population_modulus
-- name    : Chemotaxis.Paper1.weightedSignal_sub_sq_data_of_population_modulus
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:24.304475+00:00
-- url     : https://prove2.me/theorems/555e4fce-51bd-52a1-a64c-eda5b401c9c9
-- title:
--   Conditional weighted signal increment bounds from a population increment
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be the real chemotactic mobility, logistic saturation and signal production exponents, and let $\chi$ be the real chemotactic sensitivity. Only $\gamma$ enters the estimates. Fix a real population bound $M\ge 1$ and a weight $0<\eta<1$. For every real time $q$, assume the real population profile $u(q,\cdot)$ is continuous and bounded on $\mathbb R$, with $0\le u(q,x)\le M$ for every $x$. Assume every signal profile $v(q,\cdot)$ is differentiable and equals $G*u(q,\cdot)^\gamma$, where $G(x)=e^{-|x|}/2$ is the whole-line Green kernel of $1-\partial_x^2$ and $*$ denotes spatial convolution.
--
--   For fixed real reference profiles $U$ and $V$ on $\mathbb R$, write $W(q,x)=e^{\eta x}(u(q,x)-U(x))$, $S(q,x)=e^{\eta x}(v(q,x)-V(x))$ and $D(q,x)=\eta S(q,x)+e^{\eta x}(\partial_xv(q,x)-V'(x))$. Here $D$ is the formal weighted spatial derivative expression, with $V'$ interpreted as the pointwise derivative wherever it exists and as zero otherwise. No differentiability assumption on $V$ is required. For fixed real times $s$ and $t$, write $\Delta F(x)=F(s,x)-F(t,x)$ for any of these fields. Given nonnegative real numbers $H_W$ and $\rho$ specifying the population increment bound, assume $(\Delta W)^2$ is Lebesgue integrable and $\int_{\mathbb R}(\Delta W)^2\,dx\le H_W^2\rho^2$.
--
--   Under these conditions the four conclusions are
--
--   1. $(\Delta S)^2$ is Lebesgue integrable on $\mathbb R$.
--   2. $(\Delta D)^2$ is Lebesgue integrable on $\mathbb R$.
--   3. The squared signal increment satisfies
--   $$
--   \int_{\mathbb R}(\Delta S)^2\,dx\le\frac{\gamma^2M^{2(\gamma-1)}}{(1-\eta)^2}H_W^2\rho^2.
--   $$
--   4. The squared increment of the formal spatial derivative satisfies
--   $$
--   \int_{\mathbb R}(\Delta D)^2\,dx\le\frac{\gamma^2M^{2(\gamma-1)}}{1-\eta^2}H_W^2\rho^2.
--   $$
--
--   These estimates transfer the given population increment bound at the two selected times to the weighted signal and its weighted spatial derivative expression. The fixed reference profiles cancel in the increments.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingHolderExact.lean, lines 437-584, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open Chemotaxis

theorem Chemotaxis.Paper1.weightedSignal_sub_sq_data_of_population_modulus
    (p : CMParams) {M eta s t HW rho : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (hvDiff : ∀ q, Differentiable ℝ (v q))
    (hHW : 0 ≤ HW) (hrho : 0 ≤ rho)
    (hW_diff : Integrable (fun x =>
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) volume)
    (hW_diff_bound : (∫ x : ℝ,
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) ≤ HW ^ 2 * rho ^ 2) :
    Integrable (fun x =>
      (weightedSignal eta v V s x -
        weightedSignal eta v V t x) ^ 2) volume ∧
      Integrable (fun x =>
        (weightedSignalX eta v V s x -
          weightedSignalX eta v V t x) ^ 2) volume ∧
      (∫ x : ℝ,
        (weightedSignal eta v V s x -
          weightedSignal eta v V t x) ^ 2) ≤
        weightedResolverVFactor p M eta * HW ^ 2 * rho ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX eta v V s x -
          weightedSignalX eta v V t x) ^ 2) ≤
        weightedResolverVxFactor p M eta * HW ^ 2 * rho ^ 2 := by sorry
