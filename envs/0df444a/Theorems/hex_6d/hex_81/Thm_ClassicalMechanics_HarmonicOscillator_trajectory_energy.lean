-- Prove2me | Theorems.hex_6d.hex_81.Thm_ClassicalMechanics_HarmonicOscillator_trajectory_energy
-- name    : ClassicalMechanics.HarmonicOscillator.trajectory_energy
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:49:01.981864+00:00
-- url     : https://prove2.me/theorems/6d81c3fa-3a1f-41e2-b6a4-8053b5d38a64
-- title:
--   Energy of the explicit harmonic oscillator trajectory is constant
-- statement:
--   Let $S$ be a one-dimensional real harmonic oscillator with mass $m>0$ and spring constant $k>0$. Write $\omega=\sqrt{k/m}$ for its angular frequency. For initial position $x_0$ and velocity $v_0$ in the configuration line, set $x(t)=x_0\cos(\omega t)+v_0\sin(\omega t)/\omega$. Write $E_x$ for this trajectory's energy and $\lVert\cdot\rVert$ for the Euclidean norm.
--
--   $$
--   E_x(t)=\frac12\bigl(m\lVert v_0\rVert^2+k\lVert x_0\rVert^2\bigr)\qquad\text{for every }t.
--   $$
--
--   The constant energy is determined entirely by the initial position and velocity.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/ClassicalMechanics/HarmonicOscillator/Solution/Energy.lean#L50-L56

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

# The energy of the trajectories

## i. Overview

Show that the energy is a conserved quantity, i.e. a constant of motion.

## ii. Key results

- `trajectory_energy`: The energy is conserved along any trajectory.

## iii. Table of contents
- A. Conservation of energy

## iv. References

References for the classical harmonic oscillator include:

* Landau & Lifshitz, Mechanics, page 58, section 21. [ref: landau_mechanics]
-/

open Real Time ContDiff

variable (S : ClassicalMechanics.HarmonicOscillator)

open ClassicalMechanics

open ClassicalMechanics.HarmonicOscillator

/-!

## A. Conservation of energy

For a given set of initial conditions, the energy of the trajectory is constant,
due to the conservation of energy. Here we show it's value.

-/

theorem ClassicalMechanics.HarmonicOscillator.trajectory_energy (IC : InitialConditions) : S.energy (IC.trajectory S) =
    fun _ => 1/2 * (S.m * ‖IC.v₀‖ ^2 + S.k * ‖IC.x₀‖ ^ 2) := by sorry
