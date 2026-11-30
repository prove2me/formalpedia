-- Prove2me | Theorems.hex_b6.hex_30.Thm_Groundwork_Grid_U_sideN_col
-- name    : Groundwork.Grid.U_sideN_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:21:07.477295+00:00
-- url     : https://prove2.me/theorems/b630fa6b-197a-4967-bda3-48c31f088982
-- title:
--   Grid: U side N col
-- statement:
--   The number of bits on the wires of the column network (every wire counted twice).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SideNet.lean#L177-L183
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SideNet.lean#L177-L183

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8a.hex_0d.Def_StepMachines_Math_SideCodes
import Definitions.hex_a4.hex_35.Def_StepMachines_Math_CodeSeq
import Definitions.hex_98.hex_b5.Def_StepMachines_Math_Pull
import Definitions.hex_6a.hex_d7.Def_Groundwork_Grid_Size
import Definitions.hex_ea.hex_17.Def_StepMachines_Math_SideNet
set_option autoImplicit false
section
section
open Groundwork Groundwork.Grid
open Finset
open Groundwork.Prog (digit nRect tb capW priceRow priceCol BoundedInst SideNet)

theorem Groundwork.Grid.U_sideN_col (g n : ℕ) (Rm : Inst (Fin (g * g)) (List Bool)) (y : ℕ) :
    (sideN g true n Rm y).U = g ^ 2 * (g - 1) * n + priceCol g n y := by sorry
