-- Prove2me | Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
-- name    : Kyprianou.Ch06.WorkerC.continuousInverseRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:21:58.577134+00:00
-- url     : https://prove2.me/theorems/c57ff89a-ebc4-524e-8114-73b3d40ab1ce
-- title:
--   Continuous clock inverse value and restart
-- statement:
--   At a finite inverse time a continuous nondecreasing clock takes the specified level. The inverse of its restarted clock equals the difference of subsequent and current inverse times.
-- source:
--   Kyprianou (2006), Chapter 6, continuous local time restart in Theorem 6.10.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousInverseRestart {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (hmono : Monotone (fun t => L t w))
    (hcont : Continuous (fun t => L t w))
    (hzero : L 0 w = 0)
    (s u : NNReal) (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    L u w = s ∧
      ∀ r v : NNReal, inverseLocalTime L (s + r) w = (v : WithTop NNReal) →
        u ≤ v ∧ inverseLocalTime (fun t z => L (u + t) z - s) r w =
          (v - u : NNReal) := by
  sorry
