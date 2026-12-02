-- Prove2me | Theorems.hex_84.hex_52.Thm_Kyprianou_Ch06_Bridges_shiftTailImagePosV2
-- name    : Kyprianou.Ch06.Bridges.shiftTailImagePosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:27:39.405143+00:00
-- url     : https://prove2.me/theorems/84523335-7462-5a4e-966d-8da9ae07ea02
-- title:
--   Shifted strict-tail labels are exactly the positive labels
-- statement:
--   Shifting strict-tail labels down by s gives exactly the labels with positive first coordinate.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-tail strategy 793778fa for e7998f18: tail restricts to r>s then shifts r|->r-s.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.shiftTailImagePosV2
    (s : NNReal) :
    (fun a : NNReal × Nat => (a.1 - s, a.2)) '' {a : NNReal × Nat | s < a.1} = {b : NNReal × Nat | 0 < b.1} := by sorry
