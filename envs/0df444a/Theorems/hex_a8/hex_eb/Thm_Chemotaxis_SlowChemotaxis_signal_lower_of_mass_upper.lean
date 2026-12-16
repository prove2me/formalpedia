-- Prove2me | Theorems.hex_a8.hex_eb.Thm_Chemotaxis_SlowChemotaxis_signal_lower_of_mass_upper
-- name    : Chemotaxis.SlowChemotaxis.signal_lower_of_mass_upper
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:06.148072+00:00
-- url     : https://prove2.me/theorems/a8eb6e89-3e93-5242-92c4-33eeb240c52a
-- title:
--   Conditional pointwise lower bound for the chemical concentration
-- statement:
--   This conditional estimate applies at a fixed time $t\in(0,T)$ of a classical solution with horizon $T>0$ on the closed unit interval $[0,1]$. The population density $u$ and chemical concentration $v$ satisfy $u>0$ and $v\ge0$ on the entire interval at every solution time. In the interior they satisfy $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints. Subscripts denote partial derivatives in time $t$ and position $x$. The real sensitivity coefficient $\chi_0$ has no sign restriction. The flux exponent $m$, damping exponent $\alpha$, signal-production exponent $\gamma$, chemical decay coefficient $\mu$, and chemical production coefficient $\nu$ are positive. The growth coefficient $a$, damping coefficient $b$, and sensitivity attenuation exponent $\beta$ are nonnegative. The parameter $N$ is a positive integer, with no further restriction on that parameter in the statement.
--
--   Assume that the total density mass at time $t$ is $U=\int_0^1 u(t,z)\,dz$ and that $u(t,z)\le M$ at every position $z\in[0,1]$ for a real bound $M>0$. Write $C$ for the unit-interval Neumann resolvent constant giving a uniform lower bound per unit source mass for the elliptic operator $-\partial_{xx}+\mu$. Write $B_\gamma(U,M)$ for the lower bound on the spatial integral of the $\gamma$th power of the density determined by $U$ and $M$. Then
--   $$
--   v(t,x)\ge C\nu B_\gamma(U,M)\quad\text{for every }x\in[0,1].
--   $$
--
--   The estimate converts mass and an upper density bound at one time into a spatially uniform lower bound for the chemical concentration at that same time, including at the endpoints.
-- source:
--   Chemotaxis/SlowChemotaxis/SignalFloor.lean, lines 31-153, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.Paper3

theorem Chemotaxis.SlowChemotaxis.signal_lower_of_mass_upper
    (p : CM2Params) {T t uStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hM : 0 < M)
    (hmass : intervalDomainM.integral (u t) = uStar)
    (hupper : ∀ z : intervalDomainPoint, u t z ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p uStar M ≤ intervalDomainLift (v t) x := by sorry
