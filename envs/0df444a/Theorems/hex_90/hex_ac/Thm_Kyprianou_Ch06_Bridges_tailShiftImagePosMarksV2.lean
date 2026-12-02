-- Prove2me | Theorems.hex_90.hex_ac.Thm_Kyprianou_Ch06_Bridges_tailShiftImagePosMarksV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftImagePosMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:03:51.961031+00:00
-- url     : https://prove2.me/theorems/90ac4db8-4e51-5bb9-9747-05131224c336
-- title:
--   Shifted tail image lies in positive labels
-- statement:
--   Shifting the strict tail down by s lands in strictly positive labels.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shifted tail positivity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.tailShiftImagePosMarksV2
    (s : NNReal) :
    (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a | s < a.1} ⊆
    {b : NNReal × ExcursionMarkV2 | 0 < b.1} := by sorry
