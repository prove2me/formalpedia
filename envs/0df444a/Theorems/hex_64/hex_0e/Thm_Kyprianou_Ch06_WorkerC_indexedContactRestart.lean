-- Prove2me | Theorems.hex_64.hex_0e.Thm_Kyprianou_Ch06_WorkerC_indexedContactRestart
-- name    : Kyprianou.Ch06.WorkerC.indexedContactRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:06:24.33314+00:00
-- url     : https://prove2.me/theorems/640ec82a-9049-56c4-a2b6-1eaa0ad479b9
-- title:
--   Restart of locally finite contact indexing at an attained contact
-- statement:
--   For a locally finite set of positive contacts, after reaching its nth contact, the (n+k)th contact time equals the nth contact time plus the kth shifted contact time, including the case of an infinite subsequent contact time.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
open Set
open scoped NNReal
set_option autoImplicit false

/-- Contact indexing restarts at a finite contact, including possible
absence of all later contacts. -/

theorem Kyprianou.Ch06.WorkerC.indexedContactRestart (C : Set NNReal)
    (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (n : Nat) (u : NNReal)
    (hu : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ (C ∩ Ioc 0 t).ncard}) = (u : WithTop NNReal))
    (hc : (C ∩ Ioc 0 u).ncard = n) (k : Nat) (hk : 0 < k) :
    let D := {r : NNReal | 0 < r ∧ u+r ∈ C}
    (∀ t : NNReal, (D ∩ Ioc 0 t).Finite) ∧
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n+k ≤ (C ∩ Ioc 0 t).ncard}) =
      (u : WithTop NNReal) + sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | k ≤ (D ∩ Ioc 0 t).ncard}) := by
  sorry
