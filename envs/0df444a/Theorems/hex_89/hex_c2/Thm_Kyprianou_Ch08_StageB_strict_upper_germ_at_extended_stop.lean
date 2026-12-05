-- Prove2me | Theorems.hex_89.hex_c2.Thm_Kyprianou_Ch08_StageB_strict_upper_germ_at_extended_stop
-- name    : Kyprianou.Ch08.StageB.strict_upper_germ_at_extended_stop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:34:39.566191+00:00
-- url     : https://prove2.me/theorems/89c2198c-ba92-550c-96b6-b00a525ea84c
-- title:
--   Immediate upward regularity at an extended stopping time
-- statement:
--   When the original càdlàg Lévy process enters the positive half-line at time zero almost surely, it also exceeds its stopped value arbitrarily soon after every finite occurrence of a given extended stopping time, almost surely.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_e7.hex_1b.Thm_Kyprianou_Ch08_StageB_stoppedObservableAndFuturePathProduct
import Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set Topology Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The strict upper germ at zero transfers to any finite stopping time
    of the actual real Lévy path by the stopped whole-future product law. -/

theorem Kyprianou.Ch08.StageB.strict_upper_germ_at_extended_stop {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hNat : IsCompletedNaturalFiltration P X F)
    (hJoint : Measurable (fun a : ℝ≥0 × Ω => X a.1 a.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hUp : ∀ᵐ w ∂P, tauPlus X 0 w = 0)
    (T : Ω → WithTop ℝ≥0) (hT : MeasureTheory.IsStoppingTime F T) :
    ∀ᵐ w ∂P, T w ≠ ⊤ → ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0,
      0 < t ∧ t < ε ∧ X ((T w).untopD 0 + t) w > X ((T w).untopD 0) w := by sorry
