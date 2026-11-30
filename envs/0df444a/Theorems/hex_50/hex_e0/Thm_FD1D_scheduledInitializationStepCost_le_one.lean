-- Prove2me | Theorems.hex_50.hex_e0.Thm_FD1D_scheduledInitializationStepCost_le_one
-- name    : FD1D.scheduledInitializationStepCost_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:00:00.131783+00:00
-- url     : https://prove2.me/theorems/50e07a95-45fd-57b6-8b18-b0aa1bb91a93
-- title:
--   FD1 D: scheduled Initialization Step Cost le one
-- statement:
--   Every initialization match has cost at most one.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L289-L299
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L289-L299

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.scheduledInitializationStepCost_le_one {L m : ℕ}
    (initial : RefreshSupply L m)
    (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin m) :
    scheduledInitializationStepCost initial R ω demand j ≤ 1 := by sorry
