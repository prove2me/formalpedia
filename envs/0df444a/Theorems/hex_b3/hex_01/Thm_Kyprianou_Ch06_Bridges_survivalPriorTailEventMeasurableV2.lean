-- Prove2me | Theorems.hex_b3.hex_01.Thm_Kyprianou_Ch06_Bridges_survivalPriorTailEventMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.survivalPriorTailEventMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:37:51.851159+00:00
-- url     : https://prove2.me/theorems/b301a0d7-928b-51c2-bbdb-faa3f373e7ef
-- title:
--   Survival prior-tail cylinder event is measurable
-- statement:
--   Finite cylinder events combining survival, prior restriction and tail triple are measurable.
-- source:
--   Cylinder measurability for Theorem 6.15 strict-tail regeneration and stopped-measure characterisation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.survivalPriorTailEventMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) ∈ B} := by sorry
