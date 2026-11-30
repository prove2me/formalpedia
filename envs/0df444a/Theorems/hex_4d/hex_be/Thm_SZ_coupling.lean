-- Prove2me | Theorems.hex_4d.hex_be.Thm_SZ_coupling
-- name    : SZ.coupling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:30:34.363984+00:00
-- url     : https://prove2.me/theorems/4dbe9c5b-6fd5-4564-90d1-fb7e692b9daf
-- title:
--   SZ: coupling
-- statement:
--   **The coupling** `u = 4 + x = √3 (2 + y)` — the whole content of plan §1.2, and the
--   reason one witness serves both parity classes.
--
--   Source: https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/SqrtThree.lean#L106-L110
-- source:
--   https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/SqrtThree.lean#L106-L110

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
set_option autoImplicit false
open SZ

theorem SZ.coupling : 4 + witX = Real.sqrt 3 * (2 + witY) := by sorry
