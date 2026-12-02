-- Prove2me | Theorems.hex_57.hex_9e.Thm_Kyprianou_Ch06_Bridges_sliceRestrictVanishV2
-- name    : Kyprianou.Ch06.Bridges.sliceRestrictVanishV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:28:52.344532+00:00
-- url     : https://prove2.me/theorems/579eaba6-56e2-5629-9856-053a9a6267ca
-- title:
--   Double restricts across disjoint slices vanish
-- statement:
--   Double restricts of a counting measure across disjoint prior/middle/tail slices vanish. Packages restrict additivity for Theorem 6.15 part 1 regeneration.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small restrict-vanishing step reusing LINKED slice cover and disjointness.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.sliceRestrictVanishV2
    (s t : NNReal) (hle : s ≤ t)
    (mu : Measure (NNReal × ExcursionMarkV2)) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} = 0) ∧
      (((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t}).restrict
        {a : NNReal × ExcursionMarkV2 | t < a.1} = 0) ∧
      ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict
        {a : NNReal × ExcursionMarkV2 | t < a.1} = 0)) := by sorry
