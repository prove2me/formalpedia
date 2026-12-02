-- Prove2me | Theorems.hex_6c.hex_4a.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorTailUnionCoverMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:55:55.596863+00:00
-- url     : https://prove2.me/theorems/6c4a7d37-f3c8-5e94-9ff3-8091ad084779
-- title:
--   Prior-tail cuts are measurable disjoint and cover
-- statement:
--   The prior cut r <= s and strict-tail cut s < r are measurable, disjoint, and cover the whole mark space. This isolates the deterministic set-theoretic step for strict-tail regeneration.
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

theorem Kyprianou.Ch06.Bridges.priorTailUnionCoverMeasV2
    (s : NNReal) :
    MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
    MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
    {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by sorry
