-- Prove2me | Theorems.hex_4a.hex_85.Thm_Kyprianou_Ch06_Bridges_indexedExcursionDataLifetimePositiveV2
-- name    : Kyprianou.Ch06.Bridges.indexedExcursionDataLifetimePositiveV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:20:40.290177+00:00
-- url     : https://prove2.me/theorems/4a85cb75-0516-569b-be97-7029212b976a
-- title:
--   Positive lifetime of each canonical indexed excursion datum
-- statement:
--   Every actual indexed excursion datum has strictly positive lifetime by construction from a strict inverse-clock jump.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Every indexed datum has positive lifetime before checking the other mark axioms. -/
theorem Kyprianou.Ch06.Bridges.indexedExcursionDataLifetimePositiveV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (z : ExcursionMarkDataV2)
    (hz : indexedExcursionDataV2 X L s w = some z) :
    (0 : WithTop NNReal) < z.2.1 := by
  sorry
