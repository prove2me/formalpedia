-- Prove2me | Theorems.hex_4c.hex_ec.Thm_Eight_stPieces
-- name    : Eight.stPieces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:05:35.068557+00:00
-- url     : https://prove2.me/theorems/4cec8920-b738-46ea-a8dd-36e700b7917a
-- title:
--   Eight: st Pieces
-- statement:
--   Lemma 2 in the form that the networks of a grid need.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Level/End.lean#L35-L35
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Level/End.lean#L35-L35

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_38.Def_Eight_SecCrossing_LemPieces
import Definitions.hex_e7.hex_81.Def_Eight_Level_Pieces
import Definitions.hex_b1.hex_a6.Def_Eight_Level_Presents
import Definitions.hex_99.hex_09.Def_Eight_Level_Cert
import Definitions.hex_0d.hex_77.Def_Eight_Level_Min
import Definitions.hex_60.hex_5b.Def_Eight_Level_Arith
import Definitions.hex_a0.hex_b0.Def_StepMachines_Prog_GridLoop
import Definitions.hex_f4.hex_b8.Def_Eight_Level_Defs
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_d6.hex_78.Def_Eight_Level_SecPseudocode
import Definitions.hex_3a.hex_f4.Def_Eight_SecLevel_EStar
import Definitions.hex_65.hex_0a.Def_Eight_Level_End
set_option autoImplicit false
section
section
open Eight
open Groundwork Groundwork.Prog Paper

theorem Eight.stPieces : Level.StPieces := by sorry
