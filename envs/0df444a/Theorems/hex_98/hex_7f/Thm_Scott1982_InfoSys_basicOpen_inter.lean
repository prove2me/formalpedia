-- Prove2me | Theorems.hex_98.hex_7f.Thm_Scott1982_InfoSys_basicOpen_inter
-- name    : Scott1982.InfoSys.basicOpen_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:51.23307+00:00
-- url     : https://prove2.me/theorems/987f9925-b39e-4690-8d66-7856a37931aa
-- title:
--   Info Sys: basic Open inter
-- statement:
--   Intersection of basic opens: `[u] ∩ [v] = [u ∪' v]`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L36-L49
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L36-L49

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem Scott1982.InfoSys.basicOpen_inter (A : InfoSys α) (u v : Finset α) :
    A.basicOpen u ∩ A.basicOpen v = A.basicOpen (u ∪' v) := by sorry
