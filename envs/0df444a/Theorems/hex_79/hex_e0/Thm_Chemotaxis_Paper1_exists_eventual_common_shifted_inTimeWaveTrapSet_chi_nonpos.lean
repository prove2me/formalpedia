-- Prove2me | Theorems.hex_79.hex_e0.Thm_Chemotaxis_Paper1_exists_eventual_common_shifted_inTimeWaveTrapSet_chi_nonpos
-- name    : Chemotaxis.Paper1.exists_eventual_common_shifted_inTimeWaveTrapSet_chi_nonpos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:08.349327+00:00
-- url     : https://prove2.me/theorems/79e03845-db2e-50ab-9f69-1fa4fb6ce461
-- title:
--   Conditional uniform wave trapping on shifted time intervals for nonpositive sensitivity
-- statement:
--   Consider the global whole-line Cauchy density $u(t,x)$ from a bounded, uniformly continuous, nonnegative initial density $u_0$. The real exponents $m,\alpha,\gamma\ge1$ govern chemotactic mobility, logistic damping, and signal production, respectively. Assume that the chemotactic sensitivity satisfies $\chi\le0$. Let $c>0$ be the wave speed, let $\kappa=(c-\sqrt{c^2-4})/2$ be its decay rate, and let $\eta$ be a real weight exponent with $0<\eta<1$ and $0<\kappa\le\eta$. The square root is the real square root with value zero on negative inputs.
--
--   Assume that the density profile $U$ and signal profile $V$ form a traveling wave on $\mathbb R$. With primes denoting derivatives in the profile coordinate $y$, they satisfy $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ at every $y$. Both profiles tend to one as $y\to-\infty$ and zero as $y\to+\infty$. With $M_\chi$ denoting the system's wave ceiling, assume $0<U(y)\le\min\{M_\chi,e^{-\kappa y}\}$ everywhere. The profile $U$ is continuous and differentiable, its derivative is continuous and differentiable, and $U'$ tends to zero at both infinities. The profiles $V$ and $V'$ are differentiable, and $V\ge0$, $|V|\le M_\chi^\gamma$, and $|V'|\le M_\chi^\gamma$ everywhere.
--
--   The trapping conclusion is conditional on the following additional bounds and convergence. For real constants $b_{\log},D,D_J,B\ge0$ and real constants $E,K_J$, assume $|U'/U|\le b_{\log}$, $|U'|\le D$, and $|U''|\le E$ everywhere, with $U''$ continuous. The physical chemotactic flux $J=U^mV'$ is differentiable everywhere, with $|J|\le K_J$ and $|J'|\le D_J$, and $J'$ is continuous. The shifted reaction $S=U+U(1-U^\alpha)$ is continuous and satisfies $|S|\le B$. If $H_r$ denotes whole-line heat evolution for elapsed time $r$, assume that $r\mapsto(\partial_x H_r J)(x+cr)$ is Lebesgue integrable over each interval from zero to $a$, for every $a>0$ and every $x\in\mathbb R$. Finally, for all sufficiently large $t$ the function $z\mapsto e^{2\eta z}|u(t,z+ct)-U(z)|^2$ is integrable on $\mathbb R$, and its integral tends to zero as $t\to\infty$.
--
--   Let $2h>0$ be the fixed local time interval for the Cauchy evolution, so that $h$ is the spacing between consecutive restart times. For each natural number $n$, let $v_n(\tau,x)$ be the local density evolution on $0\le\tau\le2h$ initialized by the translated profile $x\mapsto u(nh,x+cnh)$. Define the moving density on the second half of that interval by $w_n(s,z)=v_n(h+s,z+c(h+s))$, where $s$ is time measured from its midpoint. Then there exist a natural number $N$ and a real constant $Q\ge1$ such that, for every natural number $n\ge N$ and every $s\in[0,h]$, the following hold.
--
--   1. The spatial profile $w_n(s,\cdot)$ is continuous and bounded on $\mathbb R$.
--   2. The profile is nonnegative and obeys the common scaled exponential barrier
--   $$
--   0\le w_n(s,z)\le Q\min\{1,e^{-\kappa z}\}\qquad\text{for every }z\in\mathbb R.
--   $$
--
--   The result places the second halves of all sufficiently late translated local trajectories in a single finite-time wave trap. The amplitude $Q$ is independent of the restart index, the elapsed time in the trapping interval, and the spatial point.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityScaledTrapFamilyNatural.lean, lines 74-254, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_dd.hex_11.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalH0
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.exists_eventual_common_shifted_inTimeWaveTrapSet_chi_nonpos
    (p : CMParams) (hchi : p.χ ≤ 0)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {Blog eta c D E Kflux FD B : ℝ}
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hkappa : 0 < kappa c) (hkappaEta : kappa c ≤ eta)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hconv : CoMovingWeightedL2Convergence eta c
      (wholeLineCauchyGlobalU p u₀) Uw) :
    ∃ N : ℕ, ∃ Q : ℝ, 1 ≤ Q ∧
      ∀ n : ℕ, N ≤ n →
        let datum := wholeLineCauchyGlobalTranslatedDatumIndex p u₀ c n
        let Traj := wholeLineCauchyBUCMildFixedPoint p
          (wholeLineCauchyGlobalClamp_pos p u₀).le
          (wholeLineCauchyGlobalSegmentTime_pos p u₀).le datum
          (wholeLineCauchyGlobalSegmentTime_rate p u₀)
        let q : ℝ → ℝ → ℝ := fun s x =>
          (wholeLineBUCTrajectoryExtend
            (wholeLineCauchyGlobalSegmentTime_pos p u₀).le Traj s).1
              (x + c * s)
        InTimeWaveTrapSet (kappa c) Q
          (wholeLineCauchyGlobalStep p u₀)
          (fun s => q (wholeLineCauchyGlobalStep p u₀ + s)) := by sorry
