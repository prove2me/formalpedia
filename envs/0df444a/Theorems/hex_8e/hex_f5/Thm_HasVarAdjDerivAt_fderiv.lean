-- Prove2me | Theorems.hex_8e.hex_f5.Thm_HasVarAdjDerivAt_fderiv
-- name    : HasVarAdjDerivAt.fderiv
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:46:41.738881+00:00
-- url     : https://prove2.me/theorems/8ef5f908-6bbf-5b69-b49c-79037377f5d2
-- title:
--   Variational adjoint derivative of differentiation in a fixed direction
-- statement:
--   Let $X$ be a proper finite-dimensional real normed space with its Borel measurable structure and an additive Haar volume measure. Let $U$ be a real normed space with a real inner product inducing an equivalent norm. For a fixed direction $a\in X$, define $D_a\varphi(x)=D\varphi(x)[a]$ using the Fréchet derivative. Let $u:X\to U$ be smooth. Write $\mathsf{AdjD}(H,u,A)$ when $A$ is a variational adjoint derivative of $H$ at $u$.
--
--   $$
--   \mathsf{AdjD}(D_a,u,-D_a), \qquad (-D_a)\psi(x)=-D\psi(x)[a].
--   $$
--
--   This gives the adjoint needed when variational differentiation passes through a spatial or time derivative.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Mathematics/VariationalCalculus/HasVarAdjDeriv.lean#L629-L657

import Definitions.hex_5c.hex_d9.Def_Physlib_Mathematics_Calculus_AdjFDeriv
import Definitions.hex_80.hex_33.Def_Physlib_Mathematics_InnerProductSpace_Adjoint
import Definitions.hex_05.hex_01.Def_Physlib_Mathematics_InnerProductSpace_Basic
import Definitions.hex_9e.hex_00.Def_Physlib_Mathematics_InnerProductSpace_Calculus
import Definitions.hex_8d.hex_8f.Def_Physlib_Mathematics_VariationalCalculus_HasVarAdjDeriv
import Definitions.hex_57.hex_18.Def_Physlib_Mathematics_VariationalCalculus_HasVarAdjoint
import Definitions.hex_c4.hex_ba.Def_Physlib_Mathematics_VariationalCalculus_IsLocalizedfunctionTransform
import Definitions.hex_88.hex_1f.Def_Physlib_Mathematics_VariationalCalculus_IsTestFunction
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_ed.hex_2d.Def_Physlib_SpaceAndTime_Time_Basic
import Definitions.hex_da.hex_5e.Def_Physlib_SpaceAndTime_Time_InnerProductSpace
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Analysis.Calculus.ContDiff.WithLp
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
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan, Joseph Tooby-Smith
-/

/-!
# Variational adjoint derivative

Variational adjoint derivative of `F` at `u` is a generalization of `(fderiv ℝ F u).adjoint`
to function spaces. In particular, variational gradient is an analog of
`gradient F u := (fderiv ℝ F u).adjoint 1`.

The definition of `HasVarAdjDerivAt` is constructed exactly such that we can prove composition
theorem saying
```
  HasVarAdjDerivAt F F' (G u)) → HasVarAdjDerivAt G G' u →
    HasVarAdjDerivAt (F ∘ G) (G' ∘ F') u
```
This theorem is the main tool to mechanistically compute variational gradient.
-/

open MeasureTheory ContDiff InnerProductSpace

variable
  {X} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  {Y} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
  {Z} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasureSpace Z]
  {U} [NormedAddCommGroup U] [NormedSpace ℝ U] [InnerProductSpace' ℝ U]
  {V} [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace' ℝ V]
  {W} [NormedAddCommGroup W] [NormedSpace ℝ W] [InnerProductSpace' ℝ W]

open HasVarAdjDerivAt

variable {μ : Measure X}

variable [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (@volume X _)]

omit [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (@volume X _)]

theorem HasVarAdjDerivAt.fderiv (u : X → U) (dx : X) (hu : ContDiff ℝ ∞ u)
    [ProperSpace X] [BorelSpace X]
    [FiniteDimensional ℝ X] [(@volume X _).IsAddHaarMeasure]:
    HasVarAdjDerivAt
      (fun (φ : X → U) x => fderiv ℝ φ x dx)
      (fun ψ x => - fderiv ℝ ψ x dx) u := by sorry
