-- Prove2me | Theorems.hex_94.hex_22.Thm_Kisage_rank_zero_of_matchA
-- name    : Kisage.rank_zero_of_matchA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:08:31.472436+00:00
-- url     : https://prove2.me/theorems/942212fb-3587-407b-9416-c117ce49fc82
-- title:
--   Kisage: rank zero of match A
-- statement:
--   `pathRank` is `0` whenever `isMatchA` holds.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L66-L71
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean#L66-L71

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
set_option autoImplicit true
open Kisage

theorem Kisage.rank_zero_of_matchA
    (actor : ActorID) (declared : Option Value) (obs : Observed) (owner : Option OwnerEntry)
    (hMatch : isMatchA actor declared obs owner = true) :
    pathRank actor declared obs owner = 0 := by sorry
