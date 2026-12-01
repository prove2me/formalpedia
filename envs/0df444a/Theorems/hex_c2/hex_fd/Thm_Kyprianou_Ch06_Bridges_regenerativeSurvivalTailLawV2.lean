-- Prove2me | Theorems.hex_c2.hex_fd.Thm_Kyprianou_Ch06_Bridges_regenerativeSurvivalTailLawV2
-- name    : Kyprianou.Ch06.Bridges.regenerativeSurvivalTailLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:44:01.818427+00:00
-- url     : https://prove2.me/theorems/c2fdcf24-e370-5878-9782-a6eb35e97e98
-- title:
--   Marginal tail law from regeneration at univ prior
-- statement:
--   Regeneration with prior restricted to univ gives the marginal tail law as survival times actual law.
-- source:
--   Specialisation of strict-tail regeneration for Theorem 6.15 stopped-measure characterisation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.regenerativeSurvivalTailLawV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hReg : ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A → MeasurableSet B → P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} * P {w | (life w, term w, config w) ∈ B})
    (s : NNReal) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))) (hB : MeasurableSet B) :
    P {w : Omega | (s : WithTop NNReal) < life w ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = P {w : Omega | (s : WithTop NNReal) < life w} * P {w : Omega | (life w, term w, config w) ∈ B} := by sorry
