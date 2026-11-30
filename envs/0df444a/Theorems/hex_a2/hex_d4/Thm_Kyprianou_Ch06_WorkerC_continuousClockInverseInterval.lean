-- Prove2me | Theorems.hex_a2.hex_d4.Thm_Kyprianou_Ch06_WorkerC_continuousClockInverseInterval
-- name    : Kyprianou.Ch06.WorkerC.continuousClockInverseInterval
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:30:43.085475+00:00
-- url     : https://prove2.me/theorems/a2d46552-2d50-5b7a-b1f0-e472501a766b
-- title:
--   Exact upper level set of a continuous clock at a finite inverse time
-- statement:
--   For a continuous monotone clock starting at zero, if the strict inverse at a level is finite, the strict upper level set equals the open upper interval from that inverse time.
-- source:
--   Kyprianou Chapter 6, inverse local time

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- A finite strict inverse of a continuous monotone clock cuts the
chronological domain exactly at the corresponding level. -/

theorem Kyprianou.Ch06.WorkerC.continuousClockInverseInterval {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (s u : NNReal)
    (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    {t | s < L t w} = Ioi u := by
  sorry
