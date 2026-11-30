-- Prove2me | Theorems.hex_58.hex_a0.Thm_Kyprianou_Ch06_WorkerC_scalarSubordinatorLaplaceExponent
-- name    : Kyprianou.Ch06.WorkerC.scalarSubordinatorLaplaceExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:46:16.120137+00:00
-- url     : https://prove2.me/theorems/58a07e42-c514-523a-8742-fa7fe8106e29
-- title:
--   Laplace exponent of a nonnegative scalar subordinator
-- statement:
--   A nonnegative real subordinator has a nonnegative drift and a Lévy measure on nonnegative times with the canonical real Laplace exponent.
-- source:
--   Doney (2007), §2.2 and Theorem 8; Kyprianou (2006), Chapters 2 and 5.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.scalarSubordinatorLaplaceExponent
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : NNReal → Omega → NNReal)
    (hS : Kyprianou.Ch06.IsSubordinatorProcess P (fun t w => (S t w : Real))) :
    ∃ (d : NNReal) (nu : Measure NNReal),
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ w, Real.exp (-(q : Real) * (S s w : Real)) ∂P) =
          Real.exp (-(s : Real) * ((d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal)) := by
  sorry
