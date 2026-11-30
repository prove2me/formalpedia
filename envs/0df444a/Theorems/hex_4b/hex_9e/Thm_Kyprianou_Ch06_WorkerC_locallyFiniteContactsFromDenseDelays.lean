-- Prove2me | Theorems.hex_4b.hex_9e.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactsFromDenseDelays
-- name    : Kyprianou.Ch06.WorkerC.locallyFiniteContactsFromDenseDelays
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:18:21.819133+00:00
-- url     : https://prove2.me/theorems/4b9eba98-98e0-5741-8cb2-37ecc4db81e5
-- title:
--   Positive locally finite contacts are enumerated by dense delayed first contacts
-- statement:
--   Every positive contact in a locally finite contact set is the first contact after a strictly positive delay in any dense time set.
-- source:
--   Kyprianou (2006), Theorem 6.10, countable contact skeleton.

import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Every positive locally finite contact is the first contact after
one member of any dense set of strictly positive delays. -/

theorem Kyprianou.Ch06.WorkerC.locallyFiniteContactsFromDenseDelays (C D : Set NNReal) (hD : Dense D)
    (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (u : NNReal) (hu : 0 < u) (hC : u ∈ C) :
    ∃ a ∈ D, 0 < a ∧ a < u ∧
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | a ≤ t ∧ t ∈ C}) =
        (u : WithTop NNReal) := by
  sorry
