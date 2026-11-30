-- Prove2me | Theorems.hex_53.hex_47.Thm_FromPrinted_SplitCount_countingCorollary
-- name    : FromPrinted.SplitCount.countingCorollary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:38:03.6575+00:00
-- url     : https://prove2.me/theorems/5347a750-3168-43a2-a01b-6870aaf8fc90
-- title:
--   Split Count: counting Corollary
-- statement:
--   **Corollary 6**, in the wording of PaperSentencesStatement.lean: `endFrom` on the proof
--   `stTiedTM` of the tied statement.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Count.lean#L182-L182
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/Count.lean#L182-L182

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_61.Def_FromPrinted_CountDefs
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_e8.hex_41.Def_SplitCount_StepOne
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_c1.hex_d5.Def_SplitCount_Suffices
import Definitions.hex_c5.hex_80.Def_SplitCount_Cert
import Definitions.hex_fd.hex_df.Def_SplitCount_Host
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
set_option autoImplicit false
section
section
open SplitCount
open FromPrinted FromPrinted.SplitCount
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ
open scoped NNReal

theorem FromPrinted.SplitCount.countingCorollary : ThreeSatStatement := by sorry
