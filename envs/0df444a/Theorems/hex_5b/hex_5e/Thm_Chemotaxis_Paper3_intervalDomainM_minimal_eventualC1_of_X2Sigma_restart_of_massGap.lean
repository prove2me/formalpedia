-- Prove2me | Theorems.hex_5b.hex_5e.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
-- name    : Chemotaxis.Paper3.intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:04:03.56293+00:00
-- url     : https://prove2.me/theorems/5b5e739b-6305-5c19-8a52-e7aa35d2b8e9
-- title:
--   Conditional exponential convergence in $C^1$ from a fractional restart bound
-- statement:
--   Let $u$ denote the population density and $v$ the chemical concentration of a global classical solution on $[0,1]$, classical on every finite positive time interval. At every positive time, $u>0$ and $v\ge 0$ on the closed interval. For time $t>0$ and position $x\in(0,1)$, the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both $u_x$ and $v_x$ vanish at $x=0,1$. The reaction coefficients satisfy $a=b=0$. The model parameters include a positive integer dimension parameter $N$, the positive exponents $\alpha$, $\gamma$, and $m$ for the reaction, signal production, and population factor in the flux, respectively, the positive signal decay and production coefficients $\mu$ and $\nu$, the nonnegative signal sensitivity exponent $\beta$, and a real chemotactic coefficient $\chi_0$ with no prescribed sign. The spatial domain is the unit interval independently of $N$.
--
--   Assume that the constant densities $u_*>0$ and $v_*\ge 0$ satisfy $u_*(a-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$. Assume also that $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$ and that there is a given $g>0$ such that the linearized growth rate on each nonconstant Neumann mode at $(u_*,v_*)$ is at most $-g$. Set $\sigma=7/8$. At a given restart time $\tau>0$, require that the fractional spectral distance from $u(\tau,\cdot)$ to $u_*$ be at most $R/2$. This distance is the square root of the sum of the squares of the Neumann cosine coefficients of $u(\tau,\cdot)-u_*$ weighted by the squared fractional power weights of order $\sigma$.
--
--   The radius is $R=\min\{r_{\mathrm{loc}},(8A+1)^{-1}\}$. Here $r_{\mathrm{loc}}$ is the local radius for the nonlinear composition estimates at $u_*$ in the fractional space of order $\sigma$. The factor $A$ is the product of the linearized smoothing constant at $(u_*,v_*)$ for gap $g$ and order $\sigma$, the uniform nonlinear composition constant at that equilibrium for the flux exponent $m$, and the mass of the singular time convolution kernel at order $\sigma$ with decay reserve $g/2-g/4$. Let $E_0$ and $E_1$ be the value and first derivative trace constants at order $\sigma$. They are the square roots of the sums of the reciprocal squared fractional power weights and of those same weights multiplied by the squared mode frequencies, respectively. Let $S$ be the uniform elliptic signal estimate constant at $u_*$ controlling the values, spatial derivatives, and Laplacians of the linear signal response and its quadratic remainder. Define $C_u=E_0+E_1$ and $C_v=4S(1+E_0+E_1)$, the population and signal factors in the bound. Under these conditions, for every $t\ge\tau$,
--   $$
--   \|u(t,\cdot)-u_*\|_{C^1([0,1])}+\|v(t,\cdot)-v_*\|_{C^1([0,1])}\le (1+C_u+C_v)R e^{(g/4)\tau}e^{-(g/4)t}.
--   $$
--   Here the $C^1$ distance is the sum of the sup norms of the difference and its first spatial derivative on the closed interval.
--
--   This conditional result turns a fractional spectral smallness bound at the specified positive restart time into a joint $C^1$ convergence estimate for both solution components from that time onward, with exponential rate $g/4$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMTheorem22MassConstraint.lean, lines 45-175, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Definitions.hex_0b.hex_a1.Def_Chemotaxis_Paper3_IntervalDomainStrongBootstrapGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainM_minimal_eventualC1_of_X2Sigma_restart_of_massGap
    (p : CM2Params) (ha0 : p.a = 0) (hb0 : p.b = 0)
    {uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    {tau : ℝ} (htau : 0 < tau)
    (hrestart :
      let sigma : ℝ := 7 / 8
      intervalDomainX2SigmaDistance sigma uStar (u tau) ≤
        intervalDomainStrongBootstrapRadiusGeneralM
          p sigma uStar vStar gap heq / 2) :
    let sigma : ℝ := 7 / 8
    let R := intervalDomainStrongBootstrapRadiusGeneralM
      p sigma uStar vStar gap heq
    let rate := gap / 4
    let Cu := intervalDomainX2SigmaValueTrace sigma +
      intervalDomainX2SigmaDerivativeTrace sigma
    let Cv := 4 * paper3UniformSignalStrongConstant p uStar heq.u_pos *
      intervalDomainX2SigmaC1Envelope sigma
    let C := (1 + Cu + Cv) * R * Real.exp (rate * tau)
    EventualExponentialC1ConvergenceWith
      intervalDomainM intervalDomainMSectorialStabilityNorms
        u v uStar vStar C rate tau := by sorry
