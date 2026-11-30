-- Prove2me | Theorems.hex_d5.hex_e0.Thm_Scott1982_InfoSys_ApproximableMap_rel_iff_forall_singleton
-- name    : Scott1982.InfoSys.ApproximableMap.rel_iff_forall_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:31.772135+00:00
-- url     : https://prove2.me/theorems/d5e0cfac-d450-41dc-9a13-95e68c86c370
-- title:
--   Approximable Map: rel iff forall singleton
-- statement:
--   **Singleton reduction** (Scott, before Def 5.2).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L43-L76
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L43-L76

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}

theorem Scott1982.InfoSys.ApproximableMap.rel_iff_forall_singleton (f : ApproximableMap A B)
    {u : Finset α} {v : Finset β} (hu : u ∈ A.Con) (hv : v ∈ B.Con) :
    f.rel u v ↔ ∀ Y ∈ v, f.rel u ({Y} : Finset β) := by sorry
