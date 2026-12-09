-- Prove2me | Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
-- name    : Noba2021.Bridges.shiftedRealRunningSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:40:29.915596+00:00
-- url     : https://prove2.me/theorems/912d6d6b-ef84-5b3c-9016-d22cd4b598b3
-- title:
--   Running supremum under a flat prehistory at a restart
-- statement:
--   The map t↦(t−s)⁺ takes the real prefix onto the nonnegative restarted prefix, equating their running suprema with no regularity assumption.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.shiftedRealRunningSup (p : ℝ≥0 → ℝ) (s t : ℝ) :
    (fun z : ℝ => p (z-s).toNNReal) '' Iic t = p '' Icc 0 (t-s).toNNReal ∧
    rsup (fun z => p (z-s).toNNReal) t = LevyExtrema.SBA.runSup p (t-s).toNNReal := by sorry
