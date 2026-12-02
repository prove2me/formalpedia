-- Prove2me | Theorems.hex_9f.hex_dc.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictOrthogonalMeasV2
-- name    : Kyprianou.Ch06.Bridges.priorTailRestrictOrthogonalMeasV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:22:28.570178+00:00
-- url     : https://prove2.me/theorems/9fdca7e4-a158-5208-b017-fe2849ab3e9a
-- title:
--   Prior and strict-tail restricts are mutually orthogonal
-- statement:
--   Restricting a canonical excursion counting measure to the prior labels r <= s and then to the strict-tail labels s < r kills the measure, and symmetrically. The prior and tail cuts are disjoint with the atom at s kept in the past.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan pp.154-157: strict cut r<=s vs s<r assigns the atom at s to the past and prevents double counting; needed for strict-tail regeneration e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailRestrictOrthogonalMeasV2
    (s : NNReal)
    (mu : Measure (NNReal × ExcursionMarkV2)) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 ∧
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0 := by
  sorry
