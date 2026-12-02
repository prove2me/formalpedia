-- Prove2me | Theorems.hex_73.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailSymmRestrictVanishMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorTailSymmRestrictVanishMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:44:13.709158+00:00
-- url     : https://prove2.me/theorems/739711c1-14ab-5a2b-a238-cc01ef833f7c
-- title:
--   Symmetric prior-tail restriction vanishes with measurable cuts
-- statement:
--   The strict-tail cut and the prior cut are measurable and disjoint in the symmetric order; restricting first to the strict tail then to the prior gives the zero measure. This isolates the disjointness needed for strict-tail regeneration.
-- source:
--   Kyprianou (2006) pp 154-157 excursion labelling; strict cut s assigns label exactly s to the past. Deterministic measure-theoretic step for e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailSymmRestrictVanishMeasV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
    MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0 := by sorry
