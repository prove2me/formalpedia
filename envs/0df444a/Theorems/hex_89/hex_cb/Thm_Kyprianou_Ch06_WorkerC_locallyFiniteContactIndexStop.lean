-- Prove2me | Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
-- name    : Kyprianou.Ch06.WorkerC.locallyFiniteContactIndexStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:16:30.351124+00:00
-- url     : https://prove2.me/theorems/89cbbb61-783e-58a8-a443-8bb827e5e966
-- title:
--   Nth positive contact is an attained stopping time for an adapted locally finite contact count
-- statement:
--   For a locally finite contact set with adapted counts, each positive index defines a stopping time whose finite value is an actual contact with the specified count.
-- source:
--   Kyprianou (2006), Theorem 6.10, marked-clock contact skeleton.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The nth positive contact is a stopping time whenever the contact
count is adapted and the contacts are locally finite almost surely. -/

theorem Kyprianou.Ch06.WorkerC.locallyFiniteContactIndexStop {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (C : Omega → Set NNReal)
    (hCount : ∀ t, @Measurable Omega Nat (F t) inferInstance (fun w => (C w ∩ Ioc 0 t).ncard))
    (hFin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite)
    (n : Nat) (hn : 0 < n) :
    let T : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    IsStopTime F T ∧ (∀ᵐ w ∂P, T w ≠ ⊤ →
      0 < (T w).untopD 0 ∧ (T w).untopD 0 ∈ C w ∧
        (C w ∩ Ioc 0 ((T w).untopD 0)).ncard = n) := by
  sorry
