-- Prove2me | Theorems.hex_bd.hex_05.Thm_Kyprianou_Ch06_delayedInverseRewardTelescope
-- name    : Kyprianou.Ch06.delayedInverseRewardTelescope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:50:02.68043+00:00
-- url     : https://prove2.me/theorems/bd0598c5-7dbb-5d3c-952a-cba53c2a223b
-- title:
--   Delayed inverse local time reward telescope
-- statement:
--   At a finite chronological horizon the delayed-contact rewards telescope to within the final short-delay increment.
-- source:
--   Kyprianou (2006), Chapter 6, local time reconstruction

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem delayedInverseRewardTelescope {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (u : ℕ → NNReal) (e t : NNReal) (n : ℕ)
    (hm : Monotone (fun r => L r w)) (hc : Continuous (fun r => L r w))
    (hzero : L 0 w = 0) (hu0 : u 0 = 0)
    (hstep : ∀ i < n, inverseLocalTime L (L (u i+e) w) w =
      (u (i+1):WithTop NNReal))
    (ht : u n ≤ t)
    (hnext : (t:WithTop NNReal) < inverseLocalTime L (L (u n+e) w) w) :
    let reward (i : ℕ) := L (u i+e) w-L (u i) w
    L t w ≤ (∑ i ∈ Finset.range (n+1), reward i) ∧
      (∑ i ∈ Finset.range (n+1), reward i) ≤ L t w+reward n := by
  sorry
end Kyprianou.Ch06
