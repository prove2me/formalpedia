-- Prove2me | Theorems.hex_89.hex_98.Thm_FromPrinted_Consequences_circuitsFrom
-- name    : FromPrinted.Consequences.circuitsFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:40:45.410846+00:00
-- url     : https://prove2.me/theorems/899824fb-39a7-4c6c-8a54-96b89954beff
-- title:
--   Consequences: circuits From
-- statement:
--   **The circuit lower bound for E^NP** (the paragraph «Circuit lower bounds» in Section 7) in its
--   three Lean forms (`ENP.CorCircuits`, `ENP.CorCircuits'`, `ENP.CorCircuitsInf`), from Corollary 6 for
--   machines cut into steps (`Eight.ViaGrouping.EngineCounts`) for the family
--   `FromPrinted.SplitCount.ENGINEsplit`, as a hypothesis.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Circuits.lean#L124-L125
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Circuits.lean#L124-L125

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d8.hex_60.Def_FromPrinted_GraphDefs
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
import Definitions.hex_26.hex_72.Def_FromPrinted_Sets
import Definitions.hex_fe.hex_6b.Def_FromPrinted_Dom
import Definitions.hex_64.hex_1e.Def_Consequences_Main
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Definitions.hex_93.hex_7c.Def_Eight_ViaGrouping_CorENP
import Definitions.hex_3c.hex_3c.Def_GraphProblems_Host
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Definitions.hex_f8.hex_c5.Def_SplitCount_Sizes
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Mathlib.Tactic
import Definitions.hex_00.hex_96.Def_FromPrinted_Circuits
set_option autoImplicit false
section
section
open Consequences
open FromPrinted FromPrinted.Consequences
open Groundwork Groundwork.Prog CountKSat GraphProblems Paper Eight Eight.ViaGrouping FromPrinted.SplitCount Turing

theorem FromPrinted.Consequences.circuitsFrom (h : EngineCounts ENGINEsplit) : Circuits := by sorry
