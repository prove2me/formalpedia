-- Prove2me | Theorems.hex_b2.hex_70.Thm_Psi_filterF_replicate_false
-- name    : Psi.filterF_replicate_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T23:09:51.770628+00:00
-- url     : https://prove2.me/theorems/b2701783-9c46-46f9-aac9-15bc2397e844
-- title:
--   Psi: filter F replicate false
-- statement:
--   The Psi construction uses the filter F replicate false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Psi/PathLemmas.lean#L458-L462
-- source:
--   https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Psi/PathLemmas.lean#L458-L462

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi

theorem Psi.filterF_replicate_false (n : Nat) :
    ((List.replicate n false).filter (· = false)).length = n := by sorry
