-- Prove2me | Theorems.hex_8a.hex_d7.Thm_stoppedCouplingConfigLawWithProbability
-- name    : stoppedCouplingConfigLawWithProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:36:05.248867+00:00
-- url     : https://prove2.me/theorems/8ad7f26d-bb09-52a5-8b53-58470b4d0ceb
-- title:
--   stoppedCouplingConfigLawWithProbability
-- statement:
--   Automatically extracted helper theorem stoppedCouplingConfigLawWithProbability from oversized parent candidate ec30cd8b9a0158ea1ada9c17182c511c731f0871a7b2af1c1596247ae6286067.
-- source:
--   candidate-decomposition:8c62e710-e4a2-5833-b9b8-0e93bd654d47:ec30cd8b9a0158ea1ada9c17182c511c731f0871a7b2af1c1596247ae6286067

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem stoppedCouplingConfigLawWithProbability
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal)
    (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (Q : Measure (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hQ : IsProbabilityMeasure Q)
    (hLifeTop : ∀ᵐ w ∂P, life w = ⊤)
    (hRestrict : ∀ᵐ z ∂Q,
      z.2.2.2 = z.1.restrict
        {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1})
    (hMap : Measure.map (fun w => (life w, term w, config w)) P =
      Measure.map (fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
        Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2) Q) :
    Measure.map config P = Measure.map (fun z => z.1) Q := by sorry
