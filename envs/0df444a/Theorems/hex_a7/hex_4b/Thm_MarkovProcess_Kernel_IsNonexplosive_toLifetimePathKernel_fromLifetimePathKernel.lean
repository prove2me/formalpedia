-- Prove2me | Theorems.hex_a7.hex_4b.Thm_MarkovProcess_Kernel_IsNonexplosive_toLifetimePathKernel_fromLifetimePathKernel
-- name    : MarkovProcess.Kernel.IsNonexplosive.toLifetimePathKernel_fromLifetimePathKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T09:30:18.192232+00:00
-- url     : https://prove2.me/theorems/a74b4718-da7d-4b48-a85a-b6acbdc4a019
-- title:
--   MarkovProcess: toLifetimePathKernel_fromLifetimePathKernel
-- statement:
--   Source-faithful Lean theorem from Scott Armstrong's MarkovProcess formalisation. The exact hypotheses and mathematical conclusion appear in the formal statement.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_9e.hex_61.Def_MarkovProcess_V3H_Lifetime_Law_b2011c24
import Definitions.hex_4d.hex_d5.Def_MarkovProcess_V3H_Lifetime_NonexplosiveTransport_b1c8e8b2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions.SumProd

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Transporting nonexplosive lifetime laws to continuous paths

This file constructs the measurable inverse of the infinite-lifetime embedding.  A kernel on
lifetime paths whose lifetime is almost surely infinite therefore gives a canonical kernel on
ordinary continuous paths, independent of the off-support default.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MarkovProcess

noncomputable section

namespace LifetimePath

variable {alpha : Type*} [TopologicalSpace alpha]









section Measurable

variable [MeasurableSpace alpha] [BorelSpace alpha]

variable [StandardBorelSpace (ContinuousPath alpha)]
  [MeasurableSpace.CountablySeparated (LifetimePath alpha)]



end Measurable
end LifetimePath

namespace Kernel

variable {beta alpha : Type*} [MeasurableSpace beta] [TopologicalSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]

variable [StandardBorelSpace (ContinuousPath alpha)]
  [MeasurableSpace.CountablySeparated (LifetimePath alpha)]













end Kernel
end
end MarkovProcess


open MarkovProcess
open MarkovProcess.Kernel
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Transporting nonexplosive lifetime laws to continuous paths

This file constructs the measurable inverse of the infinite-lifetime embedding.  A kernel on
lifetime paths whose lifetime is almost surely infinite therefore gives a canonical kernel on
ordinary continuous paths, independent of the off-support default.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal





variable {beta alpha : Type*} [MeasurableSpace beta] [TopologicalSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]

variable [StandardBorelSpace (ContinuousPath alpha)]
  [MeasurableSpace.CountablySeparated (LifetimePath alpha)]









open MarkovProcess.Kernel in

theorem MarkovProcess.Kernel.IsNonexplosive.toLifetimePathKernel_fromLifetimePathKernel
    (kappa : Kernel beta (LifetimePath alpha)) (hkappa : IsNonexplosive kappa)
    (default : ContinuousPath alpha) :
    toLifetimePathKernel (fromLifetimePathKernel kappa default) = kappa := by sorry
