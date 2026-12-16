-- Prove2me | Theorems.hex_66.hex_9c.Thm_Chemotaxis_Paper2_IntervalDomainSharpSemigroupEstimateData_Lemma_2_1_intervalDomain_sharp
-- name    : Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_1_intervalDomain_sharp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:02:04.598192+00:00
-- url     : https://prove2.me/theorems/669cde9f-47b3-5a64-97b6-d9f7e426e547
-- title:
--   Conditional sharp spectral $L^2$ estimates for the shifted Neumann heat semigroup on the unit interval
-- statement:
--   Let $\mu>0$ be the real shift parameter and let $\Delta_N$ be the Laplacian on $[0,1]$ with homogeneous Neumann conditions, meaning that the one-sided spatial derivatives vanish at both endpoints. Write $S_\mu(t)=\exp[-t(\mu-\Delta_N)]$ for the shifted heat semigroup at time $t>0$. For a real-valued function $v$ on $[0,1]$, let $a_n(v)$ denote its coefficient in the cosine mode $\cos(n\pi x)$, where $x\in[0,1]$ is the spatial variable and $n$ ranges over the nonnegative integers. The coefficients are $a_0(v)=\int_0^1 v(x)\,dx$ and $a_n(v)=2\int_0^1 v(x)\cos(n\pi x)\,dx$ for $n\ge 1$. The eigenvalue of $-\Delta_N$ for mode $n$ is $(n\pi)^2$, and $S_\mu(t)$ multiplies that mode's coefficient by $e^{-t(\mu+(n\pi)^2)}$. For a real order $s$, write $\|v\|_{s,\mathrm{cos}}=\bigl(\sum_{n=0}^{\infty}(1+(n\pi)^2)^{2s}|a_n(v)|^2\bigr)^{1/2}$ on the corresponding square-summable coefficient domain. At $s=0$ this is the unweighted coefficient norm rather than the physical $L^2$ norm.
--
--   1. Conditional smoothing and decay. For every real fractional order $\sigma\ge 0$ and every real decay rate $\delta$ with $0<\delta<\mu$, there exists a constant $C>0$ such that for every $t>0$ and every real-valued $u$ on $[0,1]$ whose cosine coefficients satisfy $\sum_{n=0}^{\infty}|a_n(u)|^2<\infty$,
--   $$
--   \|S_\mu(t)u\|_{\sigma,\mathrm{cos}}\le C t^{-\sigma}e^{-\delta t}\|u\|_{0,\mathrm{cos}}.
--   $$
--
--   2. Conditional estimate for the difference from the initial datum. For every real fractional order $\sigma$ with $0<\sigma\le 1$, there exists a constant $C>0$ such that for every $t>0$ and every real-valued $u$ on $[0,1]$ whose zero extension to $\mathbb R$ is measurable and square integrable with respect to Lebesgue measure restricted to $[0,1]$ and whose coefficients satisfy $\sum_{n=0}^{\infty}(1+(n\pi)^2)^{2\sigma}|a_n(u)|^2<\infty$,
--   $$
--   \|S_\mu(t)u-u\|_{0,\mathrm{cos}}\le C t^\sigma\|u\|_{\sigma,\mathrm{cos}}.
--   $$
--
--   The first estimate controls the positive-time fractional norm by the initial coefficient norm with both a smoothing factor and an exponential decay factor. The second controls the difference from the initial datum in the coefficient norm at rate $t^\sigma$ under the stated integrability and fractional-domain hypotheses.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Lemma 2.1, PDF p. 14.
-- source:
--   Chemotaxis/Paper2/IntervalDomainSharpSemigroupEstimateData.lean, lines 371-426, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_39.hex_f5.Def_Chemotaxis_Paper2_IntervalDomainSharpSemigroupEstimateData
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open scoped ENNReal
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
open Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2

theorem Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_1_intervalDomain_sharp
    (p : CM2Params) :
    ( (∀ sigma delta : ℝ, 0 ≤ sigma → 0 < delta → delta < p.μ →
        ∃ C > 0, ∀ t > 0, ∀ u : intervalDomain.Point → ℝ,
          IntervalDomainSharpCoeffL2 u →
          (intervalDomainSharpSemigroupEstimateData p.μ).fractionalNorm
              sigma 2
              ((intervalDomainSharpSemigroupEstimateData p.μ).semigroup t u) ≤
            C * t ^ (-sigma) * Real.exp (-(delta * t)) *
              (intervalDomainSharpSemigroupEstimateData p.μ).lpNorm 2 u) ) ∧
      (∀ sigma : ℝ, 0 < sigma → sigma ≤ 1 →
        ∃ C > 0, ∀ t > 0, ∀ u : intervalDomain.Point → ℝ,
          MemLp (intervalDomainLift u) 2 (intervalMeasure 1) →
          IntervalDomainSharpFractionalMem sigma u →
          (intervalDomainSharpSemigroupEstimateData p.μ).lpNorm 2
              (fun x =>
                (intervalDomainSharpSemigroupEstimateData p.μ).semigroup
                  t u x - u x) ≤
            C * t ^ sigma *
              (intervalDomainSharpSemigroupEstimateData p.μ).fractionalNorm
                sigma 2 u) := by sorry
