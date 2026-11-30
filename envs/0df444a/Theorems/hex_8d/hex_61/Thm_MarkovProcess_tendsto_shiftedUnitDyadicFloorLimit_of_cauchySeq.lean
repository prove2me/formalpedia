-- Prove2me | Theorems.hex_8d.hex_61.Thm_MarkovProcess_tendsto_shiftedUnitDyadicFloorLimit_of_cauchySeq
-- name    : MarkovProcess.tendsto_shiftedUnitDyadicFloorLimit_of_cauchySeq
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T09:30:44.536504+00:00
-- url     : https://prove2.me/theorems/8d615086-0e89-4229-af3d-1a8585da47a9
-- title:
--   MarkovProcess: tendsto_shiftedUnitDyadicFloorLimit_of_cauchySeq
-- statement:
--   Source-faithful Lean theorem from Scott Armstrong's MarkovProcess formalisation. The exact hypotheses and mathematical conclusion appear in the formal statement.
-- source:
--   https://github.com/scottnarmstrong/MarkovProcess/tree/1f8060caa137731fa08029592019eeaf9d997fe5

import Definitions.hex_ee.hex_88.Def_MarkovProcess_V3H_Continuity_DyadicFloor_a02de258
import Definitions.hex_45.hex_3a.Def_MarkovProcess_V3H_Continuity_KolmogorovTimeShift_b20f4218
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Process.Kolmogorov

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Nonnegative-rational time shifts

This file translates a dense-time process by a nonnegative rational time.  Translation is an
isometry of `NNRat`, so the Kolmogorov increment condition is preserved with exactly the same
exponents and constant.  The final definitions and identities identify the unit-interval
dyadic samples and canonical limit for the shifted process with samples of the original process
on the interval starting at the shift.

No global path is glued here, and no measurability of the canonical limit or modification-law
assertion is made.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace MarkovProcess

variable {Ω E : Type*}











noncomputable section

variable [PseudoMetricSpace E]





variable [CompleteSpace E]



end

end MarkovProcess


open MarkovProcess
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Nonnegative-rational time shifts

This file translates a dense-time process by a nonnegative rational time.  Translation is an
isometry of `NNRat`, so the Kolmogorov increment condition is preserved with exactly the same
exponents and constant.  The final definitions and identities identify the unit-interval
dyadic samples and canonical limit for the shifted process with samples of the original process
on the interval starting at the shift.

No global path is glued here, and no measurability of the canonical limit or modification-law
assertion is made.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal


variable {Ω E : Type*}












variable [PseudoMetricSpace E]





variable [CompleteSpace E]

open MarkovProcess in

theorem MarkovProcess.tendsto_shiftedUnitDyadicFloorLimit_of_cauchySeq
    {k : NNRat} {X : NNRat → Ω → E} {ω : Ω} {t : Set.Icc (0 : ℝ) 1}
    (h : CauchySeq (fun n : ℕ ↦ X (shiftedUnitDyadicFloorValue k n t) ω)) :
    Tendsto (fun n : ℕ ↦ X (shiftedUnitDyadicFloorValue k n t) ω) atTop
      (nhds (shiftedUnitDyadicFloorLimit k X ω t)) := by sorry
