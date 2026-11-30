-- Prove2me | Theorems.hex_91.hex_e4.Thm_Groundwork_Grid_sideN_c
-- name    : Groundwork.Grid.sideN_c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:07:03.625858+00:00
-- url     : https://prove2.me/theorems/91e4d834-2a0c-451e-a7d0-6936d19311d2
-- title:
--   Grid: side N c
-- statement:
--   The capacity of two parts is the length of their labels.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SideNet.lean#L190-L198
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Math/SideNet.lean#L190-L198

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

theorem Groundwork.Grid.sideN_c (g : ℕ) (tr : Bool) (n : ℕ) (Rm : Inst (Fin (g * g)) (List Bool)) (y : ℕ) {a b : Fin g} (hab : a ≠ b) :
    (sideN g tr n Rm y).c a b = sideCap g tr n y a b := by sorry
