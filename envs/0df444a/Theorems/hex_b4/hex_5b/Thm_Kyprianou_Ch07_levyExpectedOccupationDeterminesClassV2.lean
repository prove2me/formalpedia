-- Prove2me | Theorems.hex_b4.hex_5b.Thm_Kyprianou_Ch07_levyExpectedOccupationDeterminesClassV2
-- name    : Kyprianou.Ch07.levyExpectedOccupationDeterminesClassV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:46:06.322884+00:00
-- url     : https://prove2.me/theorems/b45b36e9-3adf-50ab-bf9f-9565d8a4c8d3
-- title:
--   Kyprianou.Ch07.levyExpectedOccupationDeterminesClassV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.levyExpectedOccupationDeterminesClassV2 from oversized parent candidate 587451ddc29317e94af418b8e15ca091c5545972046040f14be6b18be263c663.
-- source:
--   candidate-decomposition:53e61673-107b-42c6-8dd7-a00c7a509d60:587451ddc29317e94af418b8e15ca091c5545972046040f14be6b18be263c663

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
open Kyprianou.Ch07

theorem Kyprianou.Ch07.levyExpectedOccupationDeterminesClassV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let finite : Prop := ∃ a : ℝ, 0 < a ∧ (∫⁻ w, occupationTime X a w ∂P) < ⊤
    (IsTransientLevyProcess P X ↔ finite) ∧
    (IsRecurrentLevyProcess P X ↔ ¬ finite) := by sorry
