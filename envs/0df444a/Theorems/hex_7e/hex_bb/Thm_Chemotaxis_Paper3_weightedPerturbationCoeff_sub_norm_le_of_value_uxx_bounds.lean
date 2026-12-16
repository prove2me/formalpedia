-- Prove2me | Theorems.hex_7e.hex_bb.Thm_Chemotaxis_Paper3_weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds
-- name    : Chemotaxis.Paper3.weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:24.401422+00:00
-- url     : https://prove2.me/theorems/7ebb94e5-d229-59b7-8b42-c45e779d567d
-- title:
--   Conditional weighted cosine coefficient estimate between two classical time slices
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a classical parabolic–elliptic chemotaxis solution on $[0,1]$ with horizon $T>0$. For every $0<q<T$ and every $x\in[0,1]$, require $u(q,x)>0$ and $v(q,x)\ge0$. At both endpoints and all such times impose $u_x=v_x=0$. In the interior the population equation has diffusion $u_{xx}$, chemotactic flux divergence multiplied by $-\chi_0$, and reaction $u(a-bu^\alpha)$. The chemical equation is $0=v_{xx}-\mu v+\nu u^\gamma$. The model parameters include a positive integer $N$, positive exponents $\alpha,\gamma,m$, positive chemical decay and production coefficients $\mu,\nu$, respectively, a real chemotactic coefficient $\chi_0$, nonnegative reaction coefficients $a,b$, and a nonnegative sensitivity exponent $\beta$ in the factor $(1+v)^{-\beta}$.
--
--   Choose any two times $s,t\in(0,T)$, any real fractional order $\sigma\le1$, any real reference level $u_*$, and any common bound $B\ge0$. Assume that for every $x\in[0,1]$ both $|u(s,x)-u(t,x)|\le B$ and $|F(s,x)-F(t,x)|\le B$, where $F(q,\cdot)$ is the continuous representative on $[0,1]$ of the physical second spatial derivative $u_{xx}(q,\cdot)$, agreeing with that derivative in the interior.
--
--   For $q=s,t$, let $c_n(q)$ be the Neumann cosine coefficient of $u(q,\cdot)-u_*$ at mode $n=0,1,\ldots$, and let $\lambda_n=(n\pi)^2$ be the corresponding eigenvalue of the negative Neumann Laplacian. The weighted sequences with entries $(1+\lambda_n)^\sigma c_n(q)$ belong to $\ell^2$, the space of square-summable complex sequences. Under the two pointwise bounds, the conditional estimate is
--   $$
--   \left(\sum_{n=0}^{\infty}(1+\lambda_n)^{2\sigma}|c_n(s)-c_n(t)|^2\right)^{1/2}\le4B.
--   $$
--
--   The estimate converts a common uniform bound on the differences of the population values and their second spatial derivatives into a bound on the distance between the two slices in the weighted spectral sequence norm.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongTimeContinuity.lean, lines 241-379, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_39.hex_ec.Def_Chemotaxis_Paper3_IntervalDomainStrongTimeContinuity
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
open Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T s t sigma uStar B : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hs : s ∈ Set.Ioo (0 : ℝ) T) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hsigma1 : sigma ≤ 1) (hB : 0 ≤ B)
    (huBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (u s) x - intervalDomainLift (u t) x| ≤ B)
    (huxxBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3UxxPhysicalRep p u v s x -
        paper3UxxPhysicalRep p u v t x| ≤ B) :
    ‖weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u s))
          (intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol hs hsigma1) -
        weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t))
          (intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol ht hsigma1)‖ ≤ 4 * B := by sorry
