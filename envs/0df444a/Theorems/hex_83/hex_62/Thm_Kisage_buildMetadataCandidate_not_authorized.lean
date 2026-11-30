-- Prove2me | Theorems.hex_83.hex_62.Thm_Kisage_buildMetadataCandidate_not_authorized
-- name    : Kisage.buildMetadataCandidate_not_authorized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:01:00.233417+00:00
-- url     : https://prove2.me/theorems/836258fa-183f-4e18-ad56-a0e8d147cb52
-- title:
--   Kisage: build Metadata Candidate not authorized
-- statement:
--   Helper lemma: when `dec ≠ .authorized`, `buildMetadataCandidate` is `none`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L22-L27
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L22-L27

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildMetadataCandidate_not_authorized
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotAuth : dec ≠ .authorized) :
    buildMetadataCandidate path dec act declared virtualOwner obs = none := by sorry
