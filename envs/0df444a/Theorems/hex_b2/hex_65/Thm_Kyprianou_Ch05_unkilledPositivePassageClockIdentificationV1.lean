-- Prove2me | Theorems.hex_b2.hex_65.Thm_Kyprianou_Ch05_unkilledPositivePassageClockIdentificationV1
-- name    : Kyprianou.Ch05.unkilledPositivePassageClockIdentificationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:33:55.063082+00:00
-- url     : https://prove2.me/theorems/b265ca00-29c4-4960-9dd4-52ec5c7d8e9d
-- title:
--   Unkilled finite passage clock identification
-- statement:
--   Unkilled finite passage clock identification
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPositivePassageClockIdentificationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (x : Real) (w : Omega) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < Y t w}))
    (hfin : PassageFinite Y death x w) :
    T ≠ ⊤ ∧ passageFiniteTime Y death x w = T.toNNReal := by sorry
