-- Prove2me | Theorems.hex_88.hex_b0.Thm_Kyprianou_Ch08_StageB_independentFiniteObservationsGiveWholePathsV1
-- name    : Kyprianou.Ch08.StageB.independentFiniteObservationsGiveWholePathsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:38.132172+00:00
-- url     : https://prove2.me/theorems/88b09c44-267a-596b-8a0e-b22cbd410a49
-- title:
--   Independent finite observations give cylinder-measurable whole-path independence
-- statement:
--   Independence of every finite common set of time observations gives independence of whole paths for the product sigma-algebra.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.independentFiniteObservationsGiveWholePathsV1 {Ω ι T E : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → T → E) (hm : ∀ i t, Measurable (fun w => X i w t))
    (hfin : ∀ (m : ℕ) (ts : Fin m → T),
      iIndepFun (fun (i : ι) (w : Ω) (j : Fin m) => X i w (ts j)) P) :
    iIndepFun X P := by sorry
