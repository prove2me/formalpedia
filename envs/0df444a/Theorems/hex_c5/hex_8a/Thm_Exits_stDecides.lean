-- Prove2me | Theorems.hex_c5.hex_8a.Thm_Exits_stDecides
-- name    : Exits.stDecides
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:46:26.312397+00:00
-- url     : https://prove2.me/theorems/c58ace70-2d58-4745-9c9c-173ee31582be
-- title:
--   Exits: st Decides
-- statement:
--   **Theorem 2 in its decision form for step machines, with the machine named**: the machine Sat,
--   the deciding form of lines 1 to 4 of Algorithm 1, decides 3-SAT on n variables within c·2^{δn}
--   steps, for a constant c. Line 2: «for each Φ in the list that Lemma 4 computes from φ and ε do»:
--   Lemma 4 is taken from its form with a machine that prints the list.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Exits/End.lean#L92-L92
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Exits/End.lean#L92-L92

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_71.hex_a3.Def_Exits_AlgDefs
import Definitions.hex_3d.hex_6b.Def_Exits_Runs
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_25.hex_c5.Def_Exits_Grouping
import Definitions.hex_a0.hex_00.Def_Exits_Level
import Definitions.hex_40.hex_6f.Def_Exits_Count
import Definitions.hex_52.hex_21.Def_Exits_Decides
import Definitions.hex_2f.hex_9b.Def_Variance_Grouping
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_6e.hex_32.Def_Enumerate_Named
import Definitions.hex_75.hex_81.Def_Suffices_Main
import Definitions.hex_4c.hex_e9.Def_Eight_ViaGrouping_Table
import Definitions.hex_38.hex_15.Def_Exits_End
set_option autoImplicit false
section
section
open Exits
open Paper Eight

theorem Exits.stDecides : StDecides := by sorry
