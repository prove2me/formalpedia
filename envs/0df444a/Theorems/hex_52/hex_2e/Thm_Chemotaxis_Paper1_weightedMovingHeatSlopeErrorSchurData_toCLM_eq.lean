-- Prove2me | Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq
-- name    : Chemotaxis.Paper1.weightedMovingHeatSlopeErrorSchurData_toCLM_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:28:15.42885+00:00
-- url     : https://prove2.me/theorems/522e3d7e-cfdf-5d09-a13f-be0e5f940555
-- title:
--   Operator identity for the moving weighted heat difference quotient error
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and frame speed, and let $t,s>0$. Write $b=c-2\eta$ and $\lambda=\eta^2-c\eta$. For positive time $u$ define the full heat kernel at displacement $w$ by $P_u(w)=e^{\lambda u}(4\pi u)^{-1/2}\exp(-(w+bu)^2/(4u))$. Let $S_u$ be the integral operator with kernel $P_u(x-y)$ on real $L^2(\mathbb R)$ with Lebesgue measure, where $x,y\in\mathbb R$ are spatial variables. Let $B_t$ be the positive-time generator operator with kernel $\left.\partial_uP_u(x-y)\right|_{u=t}$, where the derivative is taken in time at fixed displacement. Let $E_{t,s}$ be the bounded integral operator with the signed translation-invariant kernel $(s-t)^{-1}(P_s(x-y)-P_t(x-y))-\left.\partial_uP_u(x-y)\right|_{u=t}$. The reciprocal of zero is taken to be zero in this formula and in the identity below, so no restriction $s\ne t$ is imposed.
--
--   $$
--   E_{t,s}=(s-t)^{-1}(S_s-S_t)-B_t.
--   $$
--
--   The identity identifies the integral operator of the signed kernel error with the corresponding difference quotient error in the space of bounded linear operators on whole-line $L^2$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityL2Semigroup.lean, lines 2515-2636, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedMovingHeatSlopeErrorSchurData_toCLM_eq
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (weightedMovingHeatSlopeErrorSchurData eta c t s ht hs).toCLM =
      (s - t)⁻¹ •
          (weightedMovingHeatL2CLM eta c s hs -
            weightedMovingHeatL2CLM eta c t ht) -
        weightedMovingHeatGeneratorL2CLM eta c t ht := by sorry
