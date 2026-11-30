-- Prove2me | Theorems.hex_8f.hex_ee.Thm_Wrap_Conf_num_injective
-- name    : Wrap.Conf.num_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:29:01.326209+00:00
-- url     : https://prove2.me/theorems/8fee7a38-ede2-49b2-b075-51cbc9a9a349
-- title:
--   Conf: num injective
-- statement:
--   Different elements have different numbers.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Wrap/CodingExists.lean#L41-L42
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Wrap/CodingExists.lean#L41-L42

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c2.hex_9c.Def_Wrap_Coding
import Definitions.hex_4d.hex_a1.Def_CircuitLowerBound_Tab_Sound
import Definitions.hex_c1.hex_1c.Def_ToTuring_Lib_Table
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_5d.hex_5c.Def_ToTuring_Lib_Nat1
import Mathlib.Data.Finite.Sigma
import Mathlib.Tactic.Linarith
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
set_option autoImplicit false
section
section
open Wrap Wrap.Conf
open Turing Groundwork CircuitLowerBound.Tab

theorem Wrap.Conf.num_injective {α : Type} [Finite α] : Function.Injective (num : α → ℕ) := by sorry
