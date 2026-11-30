-- Prove2me | Theorems.hex_92.hex_c3.Thm_AppRunningTime_groupingSizes
-- name    : AppRunningTime.groupingSizes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:56:35.962538+00:00
-- url     : https://prove2.me/theorems/92c3e0a9-0ac4-45a7-8c53-d64378875b0a
-- title:
--   App Running Time: grouping Sizes
-- statement:
--   The lemma on groupings with explicit cost, end of the proof: K ≤ g in both cases, and L ≤ gP + 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Main.lean#L88-L89
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Main.lean#L88-L89

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_ac.hex_90.Def_GeneralPieces_Ring_Basic
import Definitions.hex_1c.hex_e1.Def_ClauseBound_Part_Bounds
import Definitions.hex_ee.hex_0b.Def_GeneralPieces_Ring_OpFacts
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_93.hex_5e.Def_GeneralPieces_Series_Deriv
import Definitions.hex_4e.hex_a0.Def_GeneralPieces_GenF_Main
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_86.hex_22.Def_GeneralPieces_Series_LemmaQ
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
import Definitions.hex_ac.hex_88.Def_GeneralPieces_Ring_Dual
import Definitions.hex_01.hex_2f.Def_GeneralPieces_Ring_Lex
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Definitions.hex_f1.hex_d3.Def_GeneralPieces_DefGenPieces_ToPure
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_20.hex_e6.Def_GeneralPieces_Group_Calls
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_d9.hex_6d.Def_GeneralPieces_Half_Main
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Theorems.hex_5f.hex_84.Thm_GeneralPieces_groupingSizes

set_option autoImplicit false
section
section
open AppRunningTime

theorem AppRunningTime.groupingSizes : GroupingSizes := by sorry
