-- Prove2me | Theorems.hex_6f.hex_77.Thm_MarkovProcess_Semigroup_summable_poissonWeight_smul_pow_apply
-- name    : MarkovProcess.Semigroup.summable_poissonWeight_smul_pow_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T09:24:21.636453+00:00
-- url     : https://prove2.me/theorems/6f77ce35-d437-4ee1-be98-2489e1cf7784
-- title:
--   MarkovProcess: summable_poissonWeight_smul_pow_apply
-- statement:
--   Source-faithful Lean theorem from Scott Armstrong's MarkovProcess formalisation. The exact hypotheses and mathematical conclusion appear in the formal statement.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_11.hex_c9.Def_MarkovProcess_V3H_Semigroup_InvariantSet_e2a740e2
import Definitions.hex_c6.hex_f3.Def_MarkovProcess_V3H_Semigroup_PoissonInvariant_3353c646
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Poisson invariance of bounded Yosida exponentials

This file proves the uniformization argument: a normalized resolvent preserving
a closed convex set containing zero has Yosida exponentials preserving that set.
-/

open Filter Set Topology
open NormedSpace

noncomputable section

namespace MarkovProcess.Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



















namespace ContractiveResolvent

variable [CompleteSpace E]





end ContractiveResolvent

end MarkovProcess.Semigroup


open MarkovProcess
open MarkovProcess.Semigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Poisson invariance of bounded Yosida exponentials

This file proves the uniformization argument: a normalized resolvent preserving
a closed convex set containing zero has Yosida exponentials preserving that set.
-/

open Filter Set Topology
open NormedSpace



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

















open MarkovProcess.Semigroup in

theorem MarkovProcess.Semigroup.summable_poissonWeight_smul_pow_apply
    [CompleteSpace E] (Q : E →L[ℝ] E) (c : ℝ) (x : E) :
    Summable fun n : ℕ ↦ poissonWeight c n • (Q ^ n) x := by sorry
