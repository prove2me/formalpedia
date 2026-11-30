-- Prove2me | Theorems.hex_4e.hex_fa.Thm_Kyprianou_Ch05_killedPassageFiniteNullMeasurableV1
-- name    : Kyprianou.Ch05.killedPassageFiniteNullMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:46:43.590987+00:00
-- url     : https://prove2.me/theorems/4efabacd-4dc7-5397-a66e-efb901b9da5c
-- title:
--   Finite strict killed passage is null measurable
-- statement:
--   On almost every monotone path the killed clock is finite exactly when the Borel unkilled clock is below the death clock. Use the measurable clock version and almost everywhere measurable full path.
-- source:
--   Kyprianou (2006), Exercise 5.5 and Exercise 5.8; supporting lemma

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem Kyprianou.Ch05.killedPassageFiniteNullMeasurableV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta : Real) (hKilled : IsKilledSubordinator P Y death eta)
    (x : Real) (hx : 0 ≤ x) :
      NullMeasurableSet {w : Omega | PassageFinite Y death x w} P := by sorry
