-- Prove2me | Theorems.hex_7c.hex_28.Thm_SZ_witX_mem
-- name    : SZ.witX_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:11:40.347916+00:00
-- url     : https://prove2.me/theorems/7c28b505-4f1e-4766-be3c-21b711127511
-- title:
--   SZ: wit X mem
-- statement:
--   The SZ construction uses the wit X mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/SqrtThree.lean#L112-L113
-- source:
--   https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/SqrtThree.lean#L112-L113

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
set_option autoImplicit false
open SZ

theorem SZ.witX_mem : 0 ≤ witX ∧ witX ≤ 1 := by sorry
