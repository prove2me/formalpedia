-- Prove2me | Theorems.hex_83.hex_19.Thm_ClassicalMechanics_euler_lagrange_varGradient
-- name    : ClassicalMechanics.euler_lagrange_varGradient
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:48:24.392042+00:00
-- url     : https://prove2.me/theorems/8319a7a4-72d7-49c6-85e0-048ea9fa7c55
-- title:
--   The variational gradient of the action is the Euler–Lagrange operator
-- statement:
--   Let $X$ be a real Hilbert space, let $q$ be a smooth trajectory in $X$ on the real time line, and let $L(t,a,v)$ be a jointly smooth real-valued Lagrangian of time $t$, position $a\in X$, and velocity $v\in X$. Write $\mathcal A[q]=\int L(t,q(t),\dot q(t))\,dt$ for the action. With $\nabla_a$ and $\nabla_v$ denoting the respective gradients in $X$, the variational gradient in PhysLib's sense satisfies
--
--   $$
--   \frac{\delta\mathcal A}{\delta q}(t)=\nabla_a L(t,q(t),\dot q(t))-\frac{d}{dt}\bigl[\nabla_v L(t,q(t),\dot q(t))\bigr].
--   $$
--
--   This identifies the stationarity condition for the action with vanishing of the Euler–Lagrange expression along the trajectory.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/ClassicalMechanics/EulerLagrange.lean#L67-L95

import Definitions.hex_b6.hex_6d.Def_Physlib_ClassicalMechanics_EulerLagrange
import Definitions.hex_5c.hex_d9.Def_Physlib_Mathematics_Calculus_AdjFDeriv
import Definitions.hex_80.hex_33.Def_Physlib_Mathematics_InnerProductSpace_Adjoint
import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Definitions.hex_9e.hex_00.Def_Physlib_Mathematics_InnerProductSpace_Calculus
import Definitions.hex_8d.hex_8f.Def_Physlib_Mathematics_VariationalCalculus_HasVarAdjDeriv
import Definitions.hex_57.hex_18.Def_Physlib_Mathematics_VariationalCalculus_HasVarAdjoint
import Definitions.hex_fa.hex_b2.Def_Physlib_Mathematics_VariationalCalculus_HasVarGradient
import Definitions.hex_c4.hex_ba.Def_Physlib_Mathematics_VariationalCalculus_IsLocalizedfunctionTransform
import Definitions.hex_88.hex_1f.Def_Physlib_Mathematics_VariationalCalculus_IsTestFunction
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_ed.hex_2d.Def_Physlib_SpaceAndTime_Time_Basic
import Definitions.hex_30.hex_38.Def_Physlib_SpaceAndTime_Time_Derivatives
import Definitions.hex_da.hex_5e.Def_Physlib_SpaceAndTime_Time_InnerProductSpace
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan, Joseph Tooby-Smith
-/

/-!

# A. Euler–Lagrange equations

The Euler–Lagrange equations characterize stationary trajectories of an action functional. For a
Lagrangian `L t q v`, they compare the gradient with respect to position to the time derivative of
the gradient with respect to velocity.

## A.1. Mathematical setting

Trajectories take values in a complete real inner-product space `X`. The Lagrangian has type
`Time → X → X → ℝ`, and the corresponding action is the time integral of
`L t (q t) (∂ₜ q t)`.

## A.2. Main definitions and results

- `eulerLagrangeOp` defines the Euler–Lagrange operator
  `∂L/∂q - ∂ₜ (∂L/∂v)` along a trajectory.
- `eulerLagrangeOp_eq` exposes its pointwise formula.
- `eulerLagrangeOp_zero` evaluates the operator for the zero Lagrangian.
- `euler_lagrange_varGradient` proves that the variational gradient of the action equals the
  Euler–Lagrange operator for smooth trajectories and Lagrangians.
- `canonicalMomentum` and `eulerLagrange` give the covector form `∂L/∂q - dₜ(∂L/∂q̇)` for a
  Lagrangian system `S` on a normed space `E` and time origin `t₀`, with `contDiff_eulerLagrange`,
  `eulerLagrange_congr` and `eulerLagrange_congr_lagrangian`.

## A.3. Current scope

The result is formulated for smooth data and Hilbert-space-valued trajectories. Applications to
specific mechanical systems are developed in their corresponding modules, where vanishing of the
operator becomes the system's equation of motion.

-/

open MeasureTheory ContDiff InnerProductSpace Time

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

open ClassicalMechanics

theorem ClassicalMechanics.euler_lagrange_varGradient
    (L : Time → X → X → ℝ) (q : Time → X)
    (hq : ContDiff ℝ ∞ q) (hL : ContDiff ℝ ∞ ↿L) :
    _root_.varGradient (fun q' t => L t (q' t) (fderiv ℝ q' t 1)) q = eulerLagrangeOp L q := by sorry
