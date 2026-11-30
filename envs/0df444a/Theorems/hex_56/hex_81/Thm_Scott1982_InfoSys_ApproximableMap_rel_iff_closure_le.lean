-- Prove2me | Theorems.hex_56.hex_81.Thm_Scott1982_InfoSys_ApproximableMap_rel_iff_closure_le
-- name    : Scott1982.InfoSys.ApproximableMap.rel_iff_closure_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:27.16637+00:00
-- url     : https://prove2.me/theorems/56816eb2-a0f2-4e92-8050-8bee12415cf7
-- title:
--   Approximable Map: rel iff closure le
-- statement:
--   **Proposition 5.3(v).** `u f v` iff `v̄ ⊆ f(ū)`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L79-L96
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L79-L96

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}

theorem Scott1982.InfoSys.ApproximableMap.rel_iff_closure_le (f : ApproximableMap A B)
    {u : Finset α} {v : Finset β} (hu : u ∈ A.Con) (hv : v ∈ B.Con) :
    f.rel u v ↔ B.closure v hv ≤ f.toElement (A.closure u hu) := by sorry
