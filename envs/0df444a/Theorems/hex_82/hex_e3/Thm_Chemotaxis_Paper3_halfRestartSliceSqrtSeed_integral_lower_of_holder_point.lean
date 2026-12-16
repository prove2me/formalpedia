-- Prove2me | Theorems.hex_82.hex_e3.Thm_Chemotaxis_Paper3_halfRestartSliceSqrtSeed_integral_lower_of_holder_point
-- name    : Chemotaxis.Paper3.halfRestartSliceSqrtSeed_integral_lower_of_holder_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:13:18.432284+00:00
-- url     : https://prove2.me/theorems/82e3d59c-9577-571f-99ab-90ba0fbc49ce
-- title:
--   Conditional integral lower bound for a half-sized square-root seed
-- statement:
--   Let $w:[0,1]\to\mathbb R$ be continuous, let $\eta>0$ be a real threshold, and let $G\ge0$ be a real Hölder bound. Assume that $|w(x)-w(y)|\le G|x-y|^{1/2}$ for every $x,y\in[0,1]$. Fix $x_0\in[0,1]$ and assume $w(x_0)\ge\eta$. Write $S_w$ for the square-root seed associated with $w$, so that $S_w/2$ is the half-sized seed. Conditional on these assumptions, its integral satisfies
--   $$
--   \frac{\sqrt{\eta/2}}{2}\min\left\{\frac12,\left(\frac{\eta}{2(G+1)}\right)^2\right\}\le\int_0^1\frac{S_w(y)}{2}\,dy.
--   $$
--   The variable $y$ is the spatial integration variable and $dy$ is Lebesgue measure on the unit interval. No boundary condition is imposed on $w$.
--
--   The result gives a strictly positive lower bound for the mass of the half-sized seed from a single pointwise lower bound and a uniform Hölder modulus. The bound depends only on $\eta$ and $G$, not on the location of $x_0$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMHolderSeedMass.lean, lines 39-156, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_49.Def_Chemotaxis_Paper3_IntervalDomainMHolderSeedMass
import Definitions.hex_24.hex_51.Def_Chemotaxis_Paper3_IntervalDomainMPositiveHeatShiftSeed
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.halfRestartSliceSqrtSeed_integral_lower_of_holder_point
    {w : intervalDomainPoint → ℝ} {eta G : ℝ}
    (hw_cont : Continuous w)
    (heta : 0 < eta) (hG : 0 ≤ G)
    (hholder : ∀ x y : intervalDomainPoint,
      |w x - w y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2))
    {x₀ : intervalDomainPoint} (hx₀ : eta ≤ w x₀) :
    holderHalfSqrtSeedMassLower eta G ≤
      ∫ y, halfRestartSliceSqrtSeed w y ∂(intervalMeasure 1) := by sorry
