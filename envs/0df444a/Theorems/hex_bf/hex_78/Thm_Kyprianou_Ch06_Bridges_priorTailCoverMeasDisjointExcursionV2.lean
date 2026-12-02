-- Prove2me | Theorems.hex_bf.hex_78.Thm_Kyprianou_Ch06_Bridges_priorTailCoverMeasDisjointExcursionV2
-- name    : Kyprianou.Ch06.Bridges.priorTailCoverMeasDisjointExcursionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:12:58.228152+00:00
-- url     : https://prove2.me/theorems/bf7844ee-586a-502d-b637-3c7f9b0c9f1e
-- title:
--   Prior-tail cover measurability and disjointness for excursion marks
-- statement:
--   For any cutoff s, the prior label set {a | a.1 <= s} and strict tail set {a | s < a.1} over NNReal x ExcursionMarkV2 are both measurable, disjoint, and cover the whole space. This packages the partition facts needed for prior-tail restriction arguments in the excursion regeneration proof.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 154-157. Packages the prior/tail partition of the marked excursion label space needed for strict-tail regeneration (bridge e7998f18) and stopped measure characterisation (bridge bb6645a7). Follows from measurability of Prod.fst and order properties of NNReal labels; see discussion posts efec16bd (two-child split), 793778fa (strict-tail part 1), 0287c802 (stopped measure part 2), 0398e7da (PDF plan pp. 154-157).

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailCoverMeasDisjointExcursionV2 (s : NNReal) : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∧ MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} ∧ Disjoint {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} ∧ ({a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = Set.univ) := by sorry
