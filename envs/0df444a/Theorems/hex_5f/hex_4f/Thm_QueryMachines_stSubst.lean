-- Prove2me | Theorems.hex_5f.hex_4f.Thm_QueryMachines_stSubst
-- name    : QueryMachines.stSubst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:52:19.757725+00:00
-- url     : https://prove2.me/theorems/5f4f79eb-3450-46cd-adaf-3a4d47e6185a
-- title:
--   Query Machines: st Subst
-- statement:
--   `StSubst`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/QueryMachines/Runs.lean#L304-L304
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/QueryMachines/Runs.lean#L304-L304

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a5.hex_82.Def_QueryMachines_Kernel
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped
import Mathlib.Tactic
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
set_option autoImplicit false
section
section
open QueryMachines
open Groundwork QueryMachine

theorem QueryMachines.stSubst : StSubst := by sorry
