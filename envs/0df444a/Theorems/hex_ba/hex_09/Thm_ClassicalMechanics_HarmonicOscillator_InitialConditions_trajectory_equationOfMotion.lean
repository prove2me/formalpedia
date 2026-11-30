-- Prove2me | Theorems.hex_ba.hex_09.Thm_ClassicalMechanics_HarmonicOscillator_InitialConditions_trajectory_equationOfMotion
-- name    : ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory_equationOfMotion
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:48:38.353903+00:00
-- url     : https://prove2.me/theorems/ba091f31-462c-5daa-bc65-ea6213651ab6
-- title:
--   The explicit harmonic oscillator trajectory solves the equation of motion
-- statement:
--   Let $S$ be a one-dimensional real harmonic oscillator with mass $m>0$ and spring constant $k>0$. Write $\omega=\sqrt{k/m}$ for its angular frequency. For initial position $x_0$ and velocity $v_0$ in the configuration line, set $x(t)=x_0\cos(\omega t)+v_0\sin(\omega t)/\omega$.
--
--   $$
--   m\,\ddot x(t)+k\,x(t)=0\qquad\text{for every time }t.
--   $$
--
--   This establishes the equation of motion for the trajectory supplied by the initial-condition construction. In PhysLib the equation is expressed as the vanishing of the variational gradient.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Basic.lean#L191-L205

import Definitions.hex_b6.hex_6d.Def_Physlib_ClassicalMechanics_EulerLagrange
import Definitions.hex_3b.hex_45.Def_Physlib_ClassicalMechanics_HarmonicOscillator_Basic
import Definitions.hex_1e.hex_c8.Def_Physlib_ClassicalMechanics_HarmonicOscillator_Solution_Basic
import Definitions.hex_a1.hex_b9.Def_Physlib_ClassicalMechanics_HarmonicOscillator_Solution_InitialData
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
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathaneal Sajan, Joseph Tooby-Smith, Lode Vermeulen
-/

/-!
# Basic properties of trajectories

## i. Overview

To each initial condition we association a trajectory. We will prove some basic properties
of these trajectories.

Eventually we will show that these trajectories satisfy the equation of motion, for
now we can think of them as some choice of trajectory associated with the initial conditions.

## ii. Key results

- `trajectory`: The trajectory has the expected sinusoidal form.
- `trajectory_eq`: Definitonal equality for the trajectory.
- `trajectory_zero`: For zero initial conditions, the trajectory is zero.
- `trajectory_contDiff`: The time derivative of the trajectory exists and is smooth.
- `trajectory_velocity`: The velocity has the expected sinusoidal form.
- `trajectory_acceleration`: The acceleration has the expected sinusoidal form.
- `trajectory_position_at_zero`: The trajectory has the correct position at the point the initial
  conditions are specified.
- `lemma trajectory_velocity_at_zero`: The trajectory has the correct velocity at the point the
  initial conditions are specified.
- `trajectory_equationOfMotion`: The trajectories satisfy the equation of motion.

## iii. Table of contents
- A. The trajectory associated with the initial conditions
  - A.1. Definitional equality for the trajectory
- B. The trajectory for zero initial conditions
- C. Smoothness of the trajectories
- D. Velocity of the trajectories
- E. Acceleration of the trajectories
- F. The initial conditions of the trajectories
- G. Trajectories and Equation of motion

## iv. References

References for the classical harmonic oscillator include:

* Landau & Lifshitz, Mechanics, page 58, section 21. [ref: landau_mechanics]
-/

open ClassicalMechanics

open ClassicalMechanics.HarmonicOscillator

open Real Time ContDiff

variable (S : HarmonicOscillator)

open ClassicalMechanics.HarmonicOscillator.InitialConditions

/-!

## A. The trajectory associated with the initial conditions

-/

/-!

### A.1. Definitional equality for the trajectory

We show a basic definitional equality for the trajectory.

-/

/-!

## B. The trajectory for zero initial conditions

The trajectory for zero initial conditions is the zero function.

-/

/-!

## C. Smoothness of the trajectories

The trajectories for any initial conditions are smooth functions of time.

-/

/-!

## D. Velocity of the trajectories

We give a simplification of the velocity of the trajectory.

-/

/-!

## E. Acceleration of the trajectories

We give a simplification of the acceleration of the trajectory.

-/

/-!

## F. The initial conditions of the trajectories

We show that, unsurprisingly, the trajectories have the initial conditions
used to define them.

-/

/-!

## G. Trajectories and Equation of motion

The trajectories satisfy the equation of motion for the harmonic oscillator.

-/

theorem ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory_equationOfMotion (IC : InitialConditions) :
    EquationOfMotion S (IC.trajectory S) := by sorry
