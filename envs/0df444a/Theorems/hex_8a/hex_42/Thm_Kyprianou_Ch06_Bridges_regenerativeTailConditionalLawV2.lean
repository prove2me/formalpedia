-- Prove2me | Theorems.hex_8a.hex_42.Thm_Kyprianou_Ch06_Bridges_regenerativeTailConditionalLawV2
-- name    : Kyprianou.Ch06.Bridges.regenerativeTailConditionalLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:44:02.057408+00:00
-- url     : https://prove2.me/theorems/8a42c89d-6e3b-53ed-9fb7-2fbd80ad7616
-- title:
--   Conditional tail law equals actual law
-- statement:
--   Given positive prior mass, the conditional tail law given survival and prior equals the actual triple law.
-- source:
--   Conditional form of strict-tail regeneration for Theorem 6.15 first-arrival construction.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.regenerativeTailConditionalLawV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hReg : ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A → MeasurableSet B → P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} * P {w | (life w, term w, config w) ∈ B})
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPos : P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ≠ 0) :
    P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} / P {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} = P {w : Omega | (life w, term w, config w) ∈ B} := by sorry
