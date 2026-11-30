-- Prove2me | Theorems.hex_83.hex_6b.Thm_Printed_stGroupingPoly
-- name    : Printed.stGroupingPoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:40:58.156764+00:00
-- url     : https://prove2.me/theorems/836bfd6e-1b05-4177-a496-ab08a3088217
-- title:
--   Printed: st Grouping Poly
-- statement:
--   **The machine of Lemma 1 has polynomial-time steps if M has.**
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/GroupingPoly.lean#L103-L122
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/GroupingPoly.lean#L103-L122

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_ac.Def_Printed_Programs
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_73.hex_d9.Def_Eight_ViaGrouping_Keeps
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Mathlib.Tactic
import Definitions.hex_c3.hex_13.Def_Printed_GroupingPoly
set_option autoImplicit false
section
section
open Printed
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping QueryMachines QueryMachines.QueryMachine

theorem Printed.stGroupingPoly : StGroupingPoly := by sorry
