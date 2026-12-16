-- Prove2me | Theorems.hex_a3.hex_27.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:34.237712+00:00
-- url     : https://prove2.me/theorems/a327ec8c-4972-52f1-a8db-d769707407e0
-- title:
--   Conditional restart identity for a spatial difference quotient with a zeroth-order term
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for chemotactic mobility, logistic saturation, and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic coefficient. Take $M\ge 0$, $T\ge 0$, and a bounded uniformly continuous initial population $u_0$ on $\mathbb R$. Assume the supremum-norm contraction bound $|\chi|\frac{2}{\sqrt{4\pi}}L_J(2\sqrt T)+(1+L_f)T<1$, where $L_J$ and $L_f$ are the flux and logistic reaction Lipschitz bounds used at strip height $M$. Let $u$ be the fixed point of the globally truncated mild Cauchy map in the space of continuous trajectories on $[0,T]$ with values in the bounded uniformly continuous functions on $\mathbb R$. Assume that for every $t\in[0,T]$ and every $y\in\mathbb R$, $0\le u(t,y)\le M$.
--
--   Let $U$ and $V$ be the population and signal profiles of a wave of speed $c>0$. With primes denoting spatial derivatives, assume $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ on $\mathbb R$, with $(U,V)\to(1,1)$ at $-\infty$ and $(U,V)\to(0,0)$ at $+\infty$. Require $0<U(y)\le\min\{B,e^{-k(c)y}\}$ for every $y\in\mathbb R$, where $B$ is the model-dependent wave bound and $k(c)$ is the speed-dependent tail exponent. Assume $U$ is twice continuously differentiable, $U'$ tends to zero at both infinities, and $V$ is twice differentiable with $V(y)\ge 0$, $|V(y)|\le B^\gamma$, and $|V'(y)|\le B^\gamma$ everywhere. Write $J_w=U^mV'$ for the wave flux and $A[v]=v+v(1-v^\alpha)$ for the reaction shifted by addition of the population. Assume $J_w$ is differentiable everywhere with continuous derivative and $A[U]$ is continuous. Require $|U'|\le D$, $|U''|\le E$, $|J_w|\le F$, $|J_w'|\le F_1$, and $|A[U]|\le R$ everywhere, with real bounds $D,E,F,F_1,R$ and explicit restrictions $D,F_1,R\ge 0$.
--
--   Choose a restart time $a>0$ and an elapsed time $q>0$ with $a+q\le T$, an observation point $x\in\mathbb R$, a spatial increment $d\in\mathbb R$, and a zeroth-order coefficient $\eta\in\mathbb R$. For a spatial function $f$, set $Q_{\eta,d}f(y)=\eta f(y)+\delta_df(y)$, where $\delta_df(y)=(f(y+d)-f(y))/d$ for $d\ne 0$ and $\delta_0f(y)=0$. Let $S_\tau=e^{\tau(\partial_{yy}+c\partial_y-1)}$ be the shifted whole-line heat semigroup in the moving frame, where $\tau$ is elapsed time, and let $G_\tau=\partial_y S_\tau$ be its spatial gradient for $\tau>0$. Assume that $r\mapsto (G_rJ_w)(x)$ and $r\mapsto (G_rJ_w)(x+d)$ are both Lebesgue integrable over $[0,q]$, where $r$ is the heat evolution time. For a population profile $v$, put $J[v]=v^m Z_v'$, where $Z_v$ is the bounded whole-line signal satisfying $Z_v''-Z_v+v^\gamma=0$. For time $s$, set $v_s(y)=u(s,y+cs)$ using constant time extension of $u$ outside $[0,T]$, and write $w_s=v_s-U$. The conditional identity is
--
--   $$
--   \begin{aligned}
--   (Q_{\eta,d}w_{a+q})(x)={}&(S_q Q_{\eta,d}w_a)(x)\\
--   &-\chi\int_a^{a+q}\bigl(G_{a+q-s}Q_{\eta,d}(J[v_s]-J[U])\bigr)(x)\,ds\\
--   &+\int_a^{a+q}\bigl(S_{a+q-s}Q_{\eta,d}(A[v_s]-A[U])\bigr)(x)\,ds.
--   \end{aligned}
--   $$
--
--   This identity expresses the combined zeroth-order term and spatial difference quotient of the terminal perturbation through the same combination applied to the restart profile and to each source difference.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityPerturbationRestartRaw.lean, lines 266-619, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_restart_rawSpatialDQ_identity
    (p : CMParams) {M T a q eta c d x D E F FD R : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (ha : 0 < a) (hq : 0 < q) (haq : a + q ≤ T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int_x : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hgrad_int_xd : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) (x + d)) volume 0 q) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let za : Set.Icc (0 : ℝ) T :=
      ⟨a, ha.le, (le_add_of_nonneg_right hq.le).trans haq⟩
    let zaq : Set.Icc (0 : ℝ) T :=
      ⟨a + q, (add_pos ha hq).le, haq⟩
    let us : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s)
    rawSpatialDifferenceQuotient eta d
        (fun y => (Traj zaq).1 (y + c * (a + q)) - Uw y) x =
      movingFrameHeatOp c q
        (rawSpatialDifferenceQuotient eta d
          (fun y => (Traj za).1 (y + c * a) - Uw y)) x +
      (-p.χ) * (∫ s in a..(a + q),
        movingFrameHeatGradOp c (a + q - s)
          (rawSpatialDifferenceQuotient eta d (fun y =>
            wholeLineChemotaxisFlux p (us s) y -
              wholeLineChemotaxisFlux p Uw y)) x) +
      ∫ s in a..(a + q),
        movingFrameHeatOp c (a + q - s)
          (rawSpatialDifferenceQuotient eta d (fun y =>
            wholeLineCauchyShiftedReaction p (us s) y -
              wholeLineCauchyShiftedReaction p Uw y)) x := by sorry
