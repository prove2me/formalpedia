-- Prove2me | Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
-- name    : Nikodym.Scaffold.radix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:08.707178+00:00
-- url     : https://prove2.me/theorems/88a638dc-639c-56bd-80a2-9da8999b016f
-- title:
--   Scaffold: radix apply
-- statement:
--   Blueprint C02: `radix n q k i = Params.Q n q (i + 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L119-L119
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L119-L119

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}

theorem Nikodym.Scaffold.radix_apply (i : Fin k) : radix n q k i = Params.Q n q (i.val + 1) := by sorry

attribute [defeq] Nikodym.Scaffold.radix_apply
