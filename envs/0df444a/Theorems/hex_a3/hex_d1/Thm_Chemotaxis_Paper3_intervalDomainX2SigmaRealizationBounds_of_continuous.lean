-- Prove2me | Theorems.hex_a3.hex_d1.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaRealizationBounds_of_continuous
-- name    : Chemotaxis.Paper3.intervalDomainX2SigmaRealizationBounds_of_continuous
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:16:04.512873+00:00
-- url     : https://prove2.me/theorems/a3d12902-f59f-5e60-a412-78f62062c2e9
-- title:
--   Value and derivative trace bounds for fractional Neumann perturbations
-- statement:
--   Let $I=[0,1]$, let $\sigma>3/4$ be a real fractional exponent, and let $u_\ast\in\mathbb R$ be a constant reference value. Suppose that $w$ is a continuous real-valued profile on $I$ and that $w-u_\ast$ belongs to the spectral Hilbert domain $X_2^\sigma=D((\mathrm{Id}-\Delta_N)^\sigma)$. Here $\mathrm{Id}$ is the identity and $\Delta_N$ is the Laplacian with zero normal derivative at both endpoints. Membership means that the cosine coefficients of $w-u_\ast$ have summable squared magnitudes with the fractional energy weights. Let $d_\sigma(w,u_\ast)$ be the resulting spectral distance to the constant profile and let $A_\sigma$ and $B_\sigma$ be the value and derivative trace constants, respectively. For every $x\in I$, the following bounds hold.
--
--   1. The absolute value of the perturbation is bounded by the value trace constant times the spectral distance.
--   2. The magnitude of its spatial gradient, denoted by $|\nabla(w-u_\ast)(x)|$, is bounded by the derivative trace constant times the same distance.
--
--   $$
--   \begin{aligned}
--   |w(x)-u_\ast| &\le A_\sigma\,d_\sigma(w,u_\ast),\\
--   |\nabla(w-u_\ast)(x)| &\le B_\sigma\,d_\sigma(w,u_\ast).
--   \end{aligned}
--   $$
--
--   These estimates relate the physical profile and its spatial gradient to the spectral representation of the perturbation. They do not impose a separate smallness requirement.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongRealizationConstruction.lean, lines 101-325, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Definitions.hex_34.hex_9c.Def_Chemotaxis_Paper3_IntervalDomainStrongEmbedding
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainX2SigmaRealizationBounds_of_continuous
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (hsigma : 3 / 4 < sigma) (hw : Continuous w)
    (hmem : IntervalDomainX2SigmaPerturbation sigma uStar w) :
    IntervalDomainX2SigmaRealizationBounds sigma uStar w := by sorry
