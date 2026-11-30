-- Prove2me | Theorems.hex_9c.hex_36.Thm_FD1D_V5_ContinuousProcess_processLawFromState_eq_product
-- name    : FD1D.V5.ContinuousProcess.processLawFromState_eq_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:27:39.778406+00:00
-- url     : https://prove2.me/theorems/9c361b0d-b017-5798-9c71-2408bafbaeee
-- title:
--   Continuous Process: process Law From State eq product
-- statement:
--   Fixed-state process laws retain the spatial/noise product factorization.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L392-L396
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L392-L396

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.processLawFromState_eq_product
    (s₀ : SpatialState m) (a : ℝ) (fallback : Fin m) (t : ℕ) :
    processLawFromState (L := L) s₀ a fallback t =
      (spatialLawFromState (L := L) s₀ a fallback t).prod noiseLaw := by sorry
