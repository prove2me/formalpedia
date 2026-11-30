-- Prove2me | Theorems.hex_b7.hex_05.Thm_Kyprianou_Ch06_WorkerC_orderedLadderIncrementProduct
-- name    : Kyprianou.Ch06.WorkerC.orderedLadderIncrementProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:54:57.906123+00:00
-- url     : https://prove2.me/theorems/b705c6f9-de12-58d1-aed2-d993d824b22d
-- title:
--   Joint ladder increment products from stopped-information regeneration
-- statement:
--   For a bivariate process observable in nested stopped information, independence of each next increment from that information implies the full product law for any ordered finite family of increments.
-- source:
--   Kyprianou (2006), Theorem 6.10; finite-dimensional independent increments.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.orderedLadderIncrementProduct {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (Y : NNReal → Omega → NNReal × NNReal)
    (T : NNReal → Omega → WithTop NNReal)
    (hNested : ∀ a b : NNReal, a ≤ b → InformationAtStop F (T a) ≤ InformationAtStop F (T b))
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (InformationAtStop F (T t)) inferInstance (Y t))
    (hReg : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (InformationAtStop F (T s)) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ {w | Y t w - Y s w ∈ B}) =
          P D * P {w | Y t w - Y s w ∈ B}) :
    ∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ A : Fin k → Set (NNReal × NNReal), (∀ i, MeasurableSet (A i)) →
        P {w | ∀ i : Fin k, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} =
          ∏ i : Fin k, P {w | Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} := by
  sorry
