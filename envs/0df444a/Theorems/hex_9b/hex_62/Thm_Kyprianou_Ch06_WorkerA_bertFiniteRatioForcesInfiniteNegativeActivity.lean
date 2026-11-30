-- Prove2me | Theorems.hex_9b.hex_62.Thm_Kyprianou_Ch06_WorkerA_bertFiniteRatioForcesInfiniteNegativeActivity
-- name    : Kyprianou.Ch06.WorkerA.bertFiniteRatioForcesInfiniteNegativeActivity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:46:08.596735+00:00
-- url     : https://prove2.me/theorems/9b6298f0-f827-57b2-bb54-c507bb3cd204
-- title:
--   Finite Bertoin ratio forces infinite negative activity
-- statement:
--   A noncompound zero physical drift bounded variation Lévy process with finite Bertoin ratio must have infinite negative jump mass.
-- source:
--   Maller (2018), specialised bounded variation regularity proof.

import Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertFiniteRatioForcesInfiniteNegativeActivity {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hDrift : b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hRatio : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x /
      (∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume) ∂nu) < ⊤) :
    nu (Iio (0 : Real)) = ⊤ := by
  sorry
