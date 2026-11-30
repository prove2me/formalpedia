-- Prove2me | Theorems.hex_c5.hex_4e.Thm_MarkovProcess_SubMarkovKernelSemigroup_IsFellerKernelSemigroup_tendsto_integral_compactlySupported_finiteTimeKernel
-- name    : MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup.tendsto_integral_compactlySupported_finiteTimeKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-28T14:21:32.405+00:00
-- url     : https://prove2.me/theorems/c54e1ba9-1616-4ec8-a3d9-1476f0d7e737
-- title:
--   Continuity of compact-test finite-time integrals
-- statement:
--   Finite-time integrals of compactly supported continuous tests vary continuously under
--   coordinatewise convergence of the ordered observation times.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/blob/1f8060caa137731fa08029592019eeaf9d997fe5/MarkovProcess/Feller/FiniteTimeCompactTestContinuity.lean#L139-L207

import Definitions.hex_7a.hex_4f.Def_MarkovProcess_Feller_BackwardC0Recursion
import Definitions.hex_25.hex_36.Def_MarkovProcess_Feller_Semigroup
import Definitions.hex_d3.hex_90.Def_MarkovProcess_FiniteTime_CoordinateProductActiveReduction
import Definitions.hex_77.hex_47.Def_MarkovProcess_FiniteTime_CoordinateProductNormalization
import Definitions.hex_fb.hex_e2.Def_MarkovProcess_FiniteTime_FiniteProductCoordinateNormalForm
import Definitions.hex_83.hex_b5.Def_MarkovProcess_FiniteTime_FiniteProductStoneWeierstrass
import Definitions.hex_80.hex_ce.Def_MarkovProcess_FiniteTime_Kernel
import Definitions.hex_e7.hex_f8.Def_MarkovProcess_Kernel_Basic_SourceClosedV3
import Definitions.hex_ec.hex_40.Def_MarkovProcess_Kernel_C0_SourceClosedV3
import Definitions.hex_9c.hex_13.Def_MarkovProcess_Kernel_Integral_SourceClosedV3
import Definitions.hex_c9.hex_d6.Def_MarkovProcess_Kernel_KernelSemigroup_SourceClosedV3
import Definitions.hex_60.hex_2f.Def_MarkovProcess_Semigroup_Basic_SourceClosedV3
import Definitions.hex_d7.hex_2b.Def_MarkovProcess_Time_FiniteOrderedTimes
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
open MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Continuity of finite-time integrals of compactly supported tests

This file extends finite coordinate-polynomial continuity to arbitrary compactly supported
continuous tests by uniform approximation. Conservativity makes every finite-time law a
probability measure, so the approximation error is uniform in the ordered time family.

The measurable structure on a finite product need not expose an `OpensMeasurableSpace` instance
under the standing assumptions. We therefore derive strong measurability of the test from its
coordinate-polynomial approximants instead of adding that extra assumption. This is
finite-dimensional analytic infrastructure; no statement about path space is proved here.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ZeroAtInfty BigOperators CompactlySupported


variable {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
  [BorelSpace alpha] [LocallyCompactSpace alpha] [T2Space alpha]







-- This approximation argument avoids assuming `OpensMeasurableSpace (Fin n → alpha)`.

theorem MarkovProcess.SubMarkovKernelSemigroup.IsFellerKernelSemigroup.tendsto_integral_compactlySupported_finiteTimeKernel
    {P : SubMarkovKernelSemigroup alpha} (hFeller : P.IsFellerKernelSemigroup)
    (hP : P.IsConservative) {X : Type*} {l : Filter X} {n : ℕ}
    {times : X → FiniteOrderedTimes n} {times0 : FiniteOrderedTimes n}
    (ht : ∀ i, Tendsto (fun a ↦ times a i) l (nhds (times0 i)))
    (f : C_c(Fin n → alpha, ℝ)) (x : alpha) :
    Tendsto (fun a ↦ ∫ path, f path ∂finiteTimeKernel P (times a) x) l
      (nhds (∫ path, f path ∂finiteTimeKernel P times0 x)) := by sorry
