-- Prove2me | Theorems.hex_d7.hex_2c.Thm_PaddedDescent_F_Table_stT3a
-- name    : PaddedDescent.F.Table.stT3a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:26:07.81788+00:00
-- url     : https://prove2.me/theorems/d72c4be7-be61-4da1-8111-86ff4d30d0bd
-- title:
--   Table: st T3a
-- statement:
--   T3a: a tabulated instance is well-formed.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Table.lean#L143-L156
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/Table.lean#L143-L156

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_8a.hex_10.Def_StepMachines_Prog_SideBasics
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Table
open Groundwork Groundwork.Prog Finset

theorem PaddedDescent.F.Table.stT3a : StT3a := by sorry
