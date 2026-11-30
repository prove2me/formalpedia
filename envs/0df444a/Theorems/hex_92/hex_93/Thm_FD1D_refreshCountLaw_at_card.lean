-- Prove2me | Theorems.hex_92.hex_93.Thm_FD1D_refreshCountLaw_at_card
-- name    : FD1D.refreshCountLaw_at_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:31:43.925056+00:00
-- url     : https://prove2.me/theorems/929381fc-03bc-4bf8-a981-69a3b48f2fec
-- title:
--   FD1 D: refresh Count Law at card
-- statement:
--   The explicit `m`-step schedule has exactly the iid refreshed count law,
--   independently of the arbitrary initial supply and coordinate rule.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L235-L239
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L235-L239

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshCountLaw_at_card {L m : ℕ}
    (initial : RefreshSupply L m)
    (R : ReplenishmentCoordinates L m) :
    refreshCountLaw initial R m = refreshedLaw L m := by sorry
