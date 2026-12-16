-- Prove2me | Theorems.hex_84.hex_58.Thm_Chemotaxis_Paper3_cosineResolver_ge_massGap_interior
-- name    : Chemotaxis.Paper3.cosineResolver_ge_massGap_interior
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:43.750733+00:00
-- url     : https://prove2.me/theorems/845866fb-40f3-561b-a6aa-304b3ce9c271
-- title:
--   Interior source mass lower bound for the Neumann cosine resolvent
-- statement:
--   Let $\mu>0$ be the signal decay rate. Let $f$ be a continuous real function on $\mathbb R$ and let $B\geq 0$ satisfy $0\leq f(y)$ and $|f(y)|\leq B$ for every $y\in\mathbb R$. Assume that $f$ is integrable with respect to Lebesgue measure restricted to $[0,1]$. For each nonnegative integer $k$, let $\phi_k(x)=\cos(k\pi x)$ and $\lambda_k=(k\pi)^2$ be the mode and eigenvalue of the negative second derivative with homogeneous Neumann conditions at $0$ and $1$. The normalized cosine coefficients are $c_0(f)=\int_0^1 f(y)\,dy$ and $c_k(f)=2\int_0^1 f(y)\phi_k(y)\,dy$ for $k\geq 1$. Let $h_*$ denote the fixed lower bound for the Neumann heat kernel on the unit time window. Then for every $x\in(0,1)$,
--
--   $$
--   \frac{e^{-\mu}h_*}{\mu}\int_0^1 f(y)\,dy
--   \leq
--   \sum_{k=0}^{\infty}\frac{c_k(f)\phi_k(x)}{\mu+\lambda_k}.
--   $$
--
--   The estimate bounds the interior value of the Neumann resolvent from below by a fixed multiple of the total source mass on $[0,1]$. The asserted pointwise bound is restricted to the open interval.
-- source:
--   Chemotaxis/Paper3/IntervalDomainResolverMassGap.lean, lines 46-185, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7a.hex_e2.Def_Chemotaxis_PDE_Interval_IntervalNeumannFullKernel
import Definitions.hex_2d.hex_c1.Def_Chemotaxis_Paper3_IntervalDomainResolverMassGap
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.cosineResolver_ge_massGap_interior
    (p : CM2Params) {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : Continuous f) (hB : 0 ≤ B)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_bound : ∀ y, |f y| ≤ B)
    (hf_int : Integrable f (intervalMeasure 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    unitIntervalResolverMassGapConstant p * (∫ y, f y ∂(intervalMeasure 1)) ≤
      ∑' k, cosineCoeffs f k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := by sorry
