-- Prove2me | Theorems.hex_57.hex_7d.Thm_FreeCode_bruteCore_polyTimeSteps
-- name    : FreeCode.bruteCore_polyTimeSteps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:33:35.193973+00:00
-- url     : https://prove2.me/theorems/577d5fcf-9b41-41a0-a5ac-a5dfab215aa8
-- title:
--   Free Code: brute Core poly Time Steps
-- statement:
--   The steps of exhaustive search are polynomial time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Brute.lean#L102-L109
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Brute.lean#L102-L109

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_9f.hex_4f.Def_FreeCode_Code
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_d8.hex_93.Def_FreeCode_Behind
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_8d.hex_43.Def_SplitSat_Sizes
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Batteries.Data.Nat.Lemmas
import Mathlib.Tactic
import Definitions.hex_ed.hex_8d.Def_FreeCode_Brute
set_option autoImplicit false
section
section
open FreeCode
open Groundwork Groundwork.Prog Paper SplitSat

theorem FreeCode.bruteCore_polyTimeSteps : PolyTimeSteps bruteCore := by sorry
