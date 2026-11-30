-- Prove2me | Theorems.hex_b2.hex_08.Thm_Psi_areaH_replicate_true
-- name    : Psi.areaH_replicate_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T23:03:06.218486+00:00
-- url     : https://prove2.me/theorems/b20890d9-0039-43d2-adf8-52349e545fe1
-- title:
--   Psi: area H replicate true
-- statement:
--   The Psi construction uses the area H replicate true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Psi/Area.lean#L98-L108
-- source:
--   https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Psi/Area.lean#L98-L108

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi

theorem Psi.areaH_replicate_true (n : Nat) (ht : Int) (le : Bool) :
    areaH (List.replicate n true) ht le = if (le ∧ 1 ≤ n) then ht else 0 := by sorry
