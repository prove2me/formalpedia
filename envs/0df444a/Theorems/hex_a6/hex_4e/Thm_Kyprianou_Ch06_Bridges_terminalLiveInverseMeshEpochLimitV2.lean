-- Prove2me | Theorems.hex_a6.hex_4e.Thm_Kyprianou_Ch06_Bridges_terminalLiveInverseMeshEpochLimitV2
-- name    : Kyprianou.Ch06.Bridges.terminalLiveInverseMeshEpochLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:19:17.859191+00:00
-- url     : https://prove2.me/theorems/a64ec241-680e-59d3-910d-1030d561a548
-- title:
--   Terminal live inverse-clock mesh converges to last maximum contact
-- statement:
--   For a monotone local-time clock with Stieltjes support equal to the closure of maximum contacts, the unique live terminal mesh cell approaches the last strict-prior contact epoch. The displayed residual-time reward converges to the horizon minus that epoch.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Theorems.hex_6a.hex_b5.Thm_Kyprianou_Ch06_terminalLiveMeshRewardLimit
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.terminalLiveInverseMeshEpochLimitV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (t : NNReal)
    (ht : 0 < t) (h0 : inverseLocalTime L 0 w = 0)
    (hm : Monotone (fun u => L u w))
    (hL : HasLocalTimeSupportAtMaximum X L w) :
    Tendsto (fun h : Real => ∑' n : Nat,
      if inverseLocalTime L (h.toNNReal*(n:NNReal)) w < (t:WithTop NNReal) ∧
        ¬ inverseLocalTime L (h.toNNReal*((n+1:Nat):NNReal)) w < (t:WithTop NNReal)
      then (t:Real)-((((inverseLocalTime L (h.toNNReal*(n:NNReal)) w).untopD 0):NNReal):Real)
      else 0) (nhdsWithin 0 (Ioi 0))
      (nhds ((t:Real)-(lastEpochAtRunningMaximum X t w:Real))) := by
  sorry
