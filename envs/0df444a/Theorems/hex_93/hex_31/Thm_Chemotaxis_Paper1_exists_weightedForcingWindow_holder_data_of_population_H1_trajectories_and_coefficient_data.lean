-- Prove2me | Theorems.hex_93.hex_31.Thm_Chemotaxis_Paper1_exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data
-- name    : Chemotaxis.Paper1.exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:06.896985+00:00
-- url     : https://prove2.me/theorems/93314488-669e-5e20-a750-dd06c92acbee
-- title:
--   Conditional Hölder continuity of the weighted forcing near a traveling wave
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ and $\chi\in\mathbb R$ be the mobility exponent, reaction exponent, signal production exponent, and chemotactic sensitivity, respectively. Write $g(z)=z(1-z^\alpha)$ for the reaction. On $(0,T)\times\mathbb R$, with $T>0$, let the population $u$ and signal $v$ form a classical solution of $u_t=u_{xx}-\chi\partial_x(u^m v_x)+g(u)$ and $v_{xx}-v+u^\gamma=0$. Let $U$ and $V$ be the population and signal profiles of a traveling wave with speed $c>0$. They satisfy $U''+cU'-\chi(U^mV')'+g(U)=0$ and $V''-V+U^\gamma=0$ on $\mathbb R$, with $U>0$, $(U,V)\to(1,1)$ as $x\to-\infty$, and $(U,V)\to(0,0)$ as $x\to+\infty$. Primes and spatial subscripts denote spatial derivatives.
--
--   The result is conditional on the following window and data assumptions. Let $I=[a,b]$ with $0<a\le b<T$ and $b-a\le1$. Take a population bound $M\ge1$ and an exponential weight parameter $0<\eta<1$. Write $P_q(x)=u(q,x+cq)$ and $S_q(x)=v(q,x+cq)$ for the fields at time $q$ in the moving coordinate $x$. For every $q\in I$, assume that $P_q$ and $S_q$ are twice continuously differentiable in space and that $P_q$ is continuous and bounded. Assume that $U,V$ are twice continuously differentiable and that $U$ is continuous and bounded. For every $q\in I$ and $x\in\mathbb R$, require $0\le P_q(x)\le M$ and $0<U(x)\le M$. Require $S_q$ and $V$ to be the whole-line elliptic responses to $P_q^\gamma$ and $U^\gamma$, respectively, given by convolution with the kernel $e^{-|x|}/2$ of $(1-\partial_x^2)^{-1}$. Assume that there are prescribed constants $H_P,L_U\ge0$ such that $|P_s(x)-P_t(x)|\le H_P|s-t|^{1/2}$ for every $s,t\in I$ and $x\in\mathbb R$, and $|U'(x)/U(x)|\le L_U$ for every $x\in\mathbb R$.
--
--   Define the physical forcing by $f(q,x)=e^{\eta x}\bigl[-\chi\bigl((P_q^m S_q')'(x)-(U^m V')'(x)\bigr)+g(P_q(x))-g(U(x))\bigr]$. Assume that $f(q,\cdot)^2$ is Lebesgue integrable for every $q\in I$. In the expansion of the weighted chemotactic flux derivative difference before multiplication by $-\chi$, let $A_1=mS_q'P_q^{m-1}$ and $A_3=mU^{m-1}U'$ be the coefficients of the spatial derivatives of the weighted population and signal perturbations, respectively. Let $A_2$ and $A_4$ be the corresponding coefficients of the undifferentiated weighted population and signal perturbations, respectively. The population coefficient $A_2$ includes the correction from expanding the flux difference and the weight contribution $-\eta A_1$. The signal coefficient $A_4$ is independent of time and includes the weight contribution $-\eta A_3$. Let $A_5$ denote one minus the mean slope of $z\mapsto z^{1+\alpha}$ between $P_q(x)$ and $U(x)$, with the derivative used when the two values coincide. Assume that $K_1,K_2,K_3,K_4,K_5\ge0$ are pointwise absolute bounds for the respective coefficients. For $A_1,A_2,A_5$, require these bounds at every $x\in\mathbb R$ for every $q\in I$, and require each spatial slice on $I$ to be almost everywhere strongly measurable for Lebesgue measure. For the time-independent coefficients $A_3,A_4$, require the bounds at every $x\in\mathbb R$ and the same spatial measurability.
--
--   Use real $L^2(\mathbb R)$ with Lebesgue measure, and write $\|\cdot\|_2$ for its norm. Let $W$ and $X$ be trajectories from $\mathbb R$ into this space. At each $q\in I$, require $W(q)$ and $X(q)$ to agree almost everywhere with $w_q(x)=e^{\eta x}(P_q(x)-U(x))$ and $w_q'(x)=\eta w_q(x)+e^{\eta x}(P_q'(x)-U'(x))$, respectively. Define $\sigma=1/2$ if $m=1$ and $\sigma=\min\{1,m-1\}/2$ otherwise. Assume that $E_0,E_1,H_0,H_1\ge0$ satisfy $\|W(q)\|_2\le E_0$ and $\|X(q)\|_2\le E_1$ for every $q\in I$, and $\|W(s)-W(t)\|_2\le H_0|s-t|^\sigma$ and $\|X(s)-X(t)\|_2\le H_1|s-t|^\sigma$ for every $s,t\in I$.
--
--   Let $F$ be the real $L^2$ trajectory obtained from the physical forcing by evaluating it at the nearest time in $I$. Under these conditions the following conclusions hold.
--
--   1. There exists $H\ge0$ such that
--   $$
--   \|F(s)-F(t)\|_2\le H|s-t|^\sigma
--   \qquad (s,t\in I).
--   $$
--   2. The trajectory $F$ is continuous on all of $\mathbb R$.
--   3. For each $q\in I$, $F(q)$ agrees with $f(q,\cdot)$ almost everywhere in space.
--
--   The result transfers the prescribed time regularity of the weighted population perturbation and its first spatial derivative to the physical forcing associated with the full exponentially conjugated moving heat operator.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingHolderConsequencesNatural.lean, lines 86-529, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f5.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuity
import Definitions.hex_6f.hex_d9.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuityNatural
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data
    (p : CMParams) {M T eta c a b Hu Blog : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {K₁ K₂ K₃ K₄ KR EW EWx HW HWx : ℝ}
    {W X : ℝ → WholeLineRealL2}
    (hab : a ≤ b) (hdiam : b - a ≤ 1)
    (ha : 0 < a) (hbT : b < T)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huC : ∀ q ∈ Set.Icc a b, IsCUnifBdd (coMovingPath c u q))
    (hUC : IsCUnifBdd U)
    (huM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hvEq : ∀ q ∈ Set.Icc a b,
      coMovingPath c v q = frozenElliptic p (coMovingPath c u q))
    (hVEq : V = frozenElliptic p U)
    (hHu : 0 ≤ Hu)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |coMovingPath c u s x - coMovingPath c u t x| ≤
        Hu * |s - t| ^ (1 / 2 : ℝ))
    (hBlog : 0 ≤ Blog)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hKR : 0 ≤ KR)
    (hB₁_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤ K₁)
    (hB₂_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q x| ≤ K₂)
    (hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃)
    (hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄)
    (hR_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) (coMovingPath c u) U q x| ≤ KR)
    (hB₁_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fluxB1 p (coMovingPath c u) (coMovingPath c v) q) volume)
    (hB₂_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q) volume)
    (hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume)
    (hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume)
    (hR_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) (coMovingPath c u) U q x) volume)
    (hF_sq_phys : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hWrep : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta (coMovingPath c u) U q))
    (hXrep : ∀ q ∈ Set.Icc a b,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hWnorm : ∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW)
    (hXnorm : ∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx)
    (hWmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖W s - W t‖ ≤ HW * |s - t| ^ forcingTimeExponent p)
    (hXmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖X s - X t‖ ≤ HWx * |s - t| ^ forcingTimeExponent p) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab s -
            weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab t‖ ≤
          H * |s - t| ^ forcingTimeExponent p) ∧
      Continuous
        (weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab) ∧
      ∀ q ∈ Set.Icc a b,
        (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q) := by sorry
