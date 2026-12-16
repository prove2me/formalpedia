-- Prove2me | Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
-- name    : Chemotaxis.Paper1.weightedMovingHeatFullGenerator_local_integrable_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:27:42.859857+00:00
-- url     : https://prove2.me/theorems/75525d0e-ae1c-56fe-954e-e4c228f218b2
-- title:
--   Local Gaussian domination of the weighted moving heat generator kernel
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and the moving-frame speed, and fix a reference time $t>0$. For a positive time $s$ and a real spatial argument $w$, write $G_s(w)=(4\pi s)^{-1/2}e^{-w^2/(4s)}$ for the heat kernel on the line. Define the scalar kernel of the time derivative of the conjugated moving heat flow by
--   $$
--   K_s(w)=e^{(\eta^2-c\eta)s}\bigl(G_s''(w)+(c-2\eta)G_s'(w)+(\eta^2-c\eta)G_s(w)\bigr),
--   $$
--   where primes denote derivatives in $w$. There exists a constant $C\ge0$ for which both of the following hold.
--
--   1. The function $z\mapsto C e^{-z^2/(24t)}$ is Lebesgue integrable on $\mathbb R$, where $z$ is the spatial variable after translation.
--
--   2. For every real $s$ with $|s-t|<t/2$ and every $z\in\mathbb R$,
--   $$
--   \bigl|K_s(z+(c-2\eta)s)\bigr|\le C e^{-z^2/(24t)}.
--   $$
--
--   This estimate supplies one integrable spatial majorant for the translated time-derivative kernels throughout the specified open time neighborhood of $t$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityL2Semigroup.lean, lines 2055-2209, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatFullGenerator_local_integrable_bound
    {eta c t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ,
      0 ≤ C ∧
      Integrable
        (fun z : ℝ => C * Real.exp (-(1 / (24 * t)) * z ^ 2)) volume ∧
      ∀ s ∈ Metric.ball t (t / 2), ∀ z : ℝ,
        |weightedMovingHeatGeneratorBase eta c s
          (z + (c - 2 * eta) * s)| ≤
            C * Real.exp (-(1 / (24 * t)) * z ^ 2) := by sorry
