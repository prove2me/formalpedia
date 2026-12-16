-- Prove2me | Theorems.hex_a4.hex_0f.Thm_Chemotaxis_Paper1_exists_uniform_target_rawDQ_representatives_mildFixedPoint_wave
-- name    : Chemotaxis.Paper1.exists_uniform_target_rawDQ_representatives_mildFixedPoint_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:37.756907+00:00
-- url     : https://prove2.me/theorems/a40f1d98-7740-5250-af81-f0aac5e099a6
-- title:
--   Conditional uniform weighted $L^2$ bounds for forward difference quotients of a chemotaxis wave perturbation
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for chemotactic mobility, logistic reaction and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Work on the whole line $\mathbb R$. Take $M,T\ge 0$, a target time $0<t\le T$, a weight exponent $0<\eta<1$, and real initial data $u_0\in \mathrm{BUC}(\mathbb R)$, the space of bounded uniformly continuous functions with the supremum norm.
--
--   Assume that the globally truncated mild map on continuous $\mathrm{BUC}(\mathbb R)$ trajectories over $[0,T]$ has contraction coefficient $\lvert\chi\rvert\frac{2}{\sqrt{4\pi}}L_M\,2\sqrt T+\bigl(2+(\alpha+1)M^\alpha\bigr)T<1$, where $L_M=(mM^{m-1})M^\gamma+M^m(\gamma M^{\gamma-1})$ is the flux Lipschitz bound on the density range $[0,M]$. The mild map clips its density inputs to this range in the nonlinear sources. It uses the heat flow with generator $\partial_{xx}-1$, with the spatial derivative of that flow applied to the chemotactic flux with coefficient $-\chi$, and the flow itself applied to the shifted reaction $a+g(a)$, where $g(a)=a(1-a^\alpha)$. Write $u(s,x)$ for the density at time $s$ and position $x$ in the fixed point with initial datum $u_0$. Assume $0\le u(s,x)\le M$ for every $s\in[0,T]$ and every $x\in\mathbb R$. Outside the time interval the trajectory is extended by its nearest endpoint value.
--
--   Let $U$ and $V$ be real density and signal profiles of a traveling wave with speed $c>0$. With primes denoting spatial derivatives, write $J(y)=U(y)^mV'(y)$ for its chemotactic flux at position $y$. The profiles satisfy $U''+cU'-\chi J'+g(U)=0$ and $V''-V+U^\gamma=0$ everywhere and tend to $(1,1)$ at $-\infty$ and $(0,0)$ at $+\infty$. Define $M_\chi=1$ for $\chi\le 0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ for $\chi>0$. Assume $M_\chi\le M$ and $0<U(y)\le\min\{M_\chi,e^{-\kappa y}\}$ for every $y\in\mathbb R$, where $\kappa=(c-\sqrt{\max\{c^2-4,0\}})/2$.
--
--   Assume that $U$ is continuously differentiable, $U'$ is differentiable everywhere and tends to zero at both spatial infinities, and $V$ and $V'$ are differentiable everywhere. Require $V(y)\ge 0$, $|V(y)|\le M_\chi^\gamma$ and $|V'(y)|\le M_\chi^\gamma$ for every $y$. Assume that $U''$ is continuous, that $J$ is differentiable everywhere with continuous derivative, and that the shifted wave reaction $R(y)=U(y)+g(U(y))$ is continuous. Take real bounds $B_{\log},D,E,K_J,D_J,B$ with $B_{\log},D,D_J,B\ge 0$, and assume that for every $y$ one has $|U'(y)/U(y)|\le B_{\log}$, $|U'(y)|\le D$, $|U''(y)|\le E$, $|J(y)|\le K_J$, $|J'(y)|\le D_J$, and $|R(y)|\le B$.
--
--   For every $q>0$ and every $x\in\mathbb R$, assume that the moving-frame heat-gradient action $r\mapsto e^{-r}\int_{\mathbb R}G_r'(x+cr-y)J(y)\,dy$ is Lebesgue integrable over the time interval from $0$ to $q$. Here $r>0$ is the heat time and $G_r(z)=(4\pi r)^{-1/2}e^{-z^2/(4r)}$ is the whole-line heat kernel with spatial argument $z$. Define the moving-frame perturbation by $f_s(x)=u(s,x+cs)-U(x)$. Assume that for every $s\in[0,T]$ the function $x\mapsto e^{2\eta x}|f_s(x)|^2$ is Lebesgue integrable and has integral at most $F^2$, where $F\ge 0$.
--
--   Under these assumptions, there exists a real constant $C\ge 0$ such that for every pair of nonnegative integers $N,n$ there is an element $Z_{N,n}$ of the real Lebesgue space $L^2(\mathbb R)$ satisfying both conditions below. Here $h_n=1/(n+1)$ is the forward step and $w_N(x)=e^{2\eta x}/(1+e^{2\eta(x-N)})$ is the capped weight with cap location $N$.
--
--   $$
--   \begin{aligned}
--   (1)\quad Z_{N,n}(x)&=\sqrt{w_N(x)}\left(\eta f_t(x)+\frac{f_t(x+h_n)-f_t(x)}{h_n}\right) &&\text{for Lebesgue-almost every }x\in\mathbb R,\\
--   (2)\quad \|Z_{N,n}\|_{L^2(\mathbb R)}&\le C.
--   \end{aligned}
--   $$
--
--   The result provides a single bound at the prescribed positive time as the cap recedes and the forward step shrinks independently. It concerns the capped quotient with its weight correction $\eta f_t$ and does not assert convergence of the representatives or a bound uniform in the target time.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientNatural.lean, lines 110-381, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
open Chemotaxis

theorem Chemotaxis.Paper1.exists_uniform_target_rawDQ_representatives_mildFixedPoint_wave
    (p : CMParams)
    {M T Blog eta c t F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht : 0 < t) (htT : t ≤ T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hF : 0 ≤ F)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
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
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, ∃ Z : WholeLineRealL2,
      ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
        capWeightSqrt eta (N : ℝ) x *
          rawSpatialDifferenceQuotient eta ((1 : ℝ) / (n + 1))
            (fun y =>
              (wholeLineBUCTrajectoryExtend hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
                  (y + c * t) - Uw y) x) ∧
      ‖Z‖ ≤ C := by sorry
