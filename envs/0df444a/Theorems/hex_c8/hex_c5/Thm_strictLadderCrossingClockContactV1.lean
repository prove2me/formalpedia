-- Prove2me | Theorems.hex_c8.hex_c5.Thm_strictLadderCrossingClockContactV1
-- name    : strictLadderCrossingClockContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:44:07.577877+00:00
-- url     : https://prove2.me/theorems/c8c581f6-12ef-583f-8ceb-7e7696e6e030
-- title:
--   Strict ladder-height passage at a right-accumulating clock contact
-- statement:
--   If the running maximum stays at or below a level through a contact time and is strictly above it at every later time, and the clock grows immediately to the right, the killed ladder-height passage occurs at the clock level of the contact. The ladder overshoot is the chronological running maximum at that contact minus the barrier.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.DenselyOrdered
open Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem strictLadderCrossingClockContactV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (t : NNReal) (x : ℝ)
    (hL : Monotone (fun u => L u w))
    (hR : ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (hUp : ∀ u > t, L t w < L u w)
    (hPre : ∀ u ≤ t, runningMaximum X u w ≤ x)
    (hPost : ∀ u > t, x < runningMaximum X u w) :
    let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
    let death := fun z => sSup (Set.range fun u => (L u z : WithTop NNReal))
    strictUpcrossing Y death x w = (L t w : WithTop NNReal) ∧
      passageOvershoot Y death x w = runningMaximum X t w - x := by sorry
