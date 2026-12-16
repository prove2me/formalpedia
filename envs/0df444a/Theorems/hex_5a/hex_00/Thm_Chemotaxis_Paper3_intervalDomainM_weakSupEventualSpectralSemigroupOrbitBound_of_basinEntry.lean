-- Prove2me | Theorems.hex_5a.hex_00.Thm_Chemotaxis_Paper3_intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
-- name    : Chemotaxis.Paper3.intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:12:16.822838+00:00
-- url     : https://prove2.me/theorems/5a000696-38ae-5577-9aaf-c4d6c13da3c7
-- title:
--   Conditional uniform eventual exponential convergence from supremum-norm basin entry
-- statement:
--   Consider the chemotaxis system on $[0,1]$ with population density $u$, chemical concentration $v$, and homogeneous Neumann conditions for both fields at the endpoints. At positive times and in the interior it satisfies $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote partial derivatives in time $t$ and space $x$. The dimension parameter $N$ is a positive integer. The real model parameters are the sensitivity $\chi_0$, the flux exponent $m>0$, the attenuation exponent $\beta\ge 0$, the growth and damping coefficients $a,b\ge 0$, the damping exponent $\alpha>0$, the signal removal and production coefficients $\mu,\nu>0$, and the production exponent $\gamma>0$. A constant equilibrium $(u_*,v_*)$ has positive population $u_*$ and nonnegative signal $v_*$ satisfying the stationary equations for constant fields.
--
--   Assume the following uniform basin entry property. For every regularity exponent $\sigma$ with $3/4<\sigma<1$, every constant equilibrium $(u_*,v_*)$, and every $g$ that is a spectral gap for its unit-interval Neumann linearization, there exist a supremum-norm radius $\delta_{\mathrm e}>0$ and an entry time $t_{\mathrm e}>0$. For every bounded continuous initial population $u_0$ that is strictly positive on $[0,1]$ and supremum-norm close to $u_*$ within that radius, and for every global classical solution with initial population trace $u_0$, the population at $t_{\mathrm e}$ is an $X_2^\sigma$ perturbation of $u_*$. Its distance from $u_*$ in this Neumann spectral regularity space is at most half the strong stability radius for the model parameters, $\sigma$, the equilibrium, and $g$. Here the initial trace is the population profile attained as time tends to zero from above. The global classical solutions have $u>0$ and $v\ge 0$ on the closed interval at all positive times.
--
--   Under this basin entry assumption, the conclusion is conditional on $a>0$ and on linear stability of the chosen constant equilibrium $(u_*,v_*)$ with respect to the unit-interval Neumann spectrum. For every such equilibrium there exist a supremum-norm radius $\delta>0$, a constant $C>0$, a rate $r>0$, and a time $t_0>0$. For every bounded continuous initial population $u_0$ strictly positive on $[0,1]$ and supremum-norm close to $u_*$ within $\delta$, every global classical solution with that initial population trace satisfies
--
--   $$
--   d_{C^1}\bigl(u(t,\cdot),u_*\bigr)+d_{C^1}\bigl(v(t,\cdot),v_*\bigr)\le C\exp(-rt),\qquad t\ge t_0.
--   $$
--
--   Here $d_{C^1}$ is the spatial $C^1$ distance on the closed interval, measuring deviations of a profile and its first derivative from those of the indicated constant profile.
--
--   The result turns a uniform finite-time entry assumption in a stronger spatial norm into an eventual exponential estimate for solutions starting from supremum-norm close data. The radius, bound, decay rate, and starting time are uniform over the admitted data and solutions for each eligible equilibrium.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongBasinEntryGeneralM.lean, lines 58-169, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_74.hex_50.Def_Chemotaxis_Paper3_IntervalDomainStrongBasinEntryGeneralM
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

theorem Chemotaxis.Paper3.intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
    (p : CM2Params)
    (hentry : IntervalDomainMSupToStrongBasinEntry p) :
    IntervalDomainMWeakSupEventualSpectralSemigroupOrbitBound p := by sorry
