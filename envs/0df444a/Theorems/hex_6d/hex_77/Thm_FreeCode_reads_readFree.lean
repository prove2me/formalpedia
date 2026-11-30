-- Prove2me | Theorems.hex_6d.hex_77.Thm_FreeCode_reads_readFree
-- name    : FreeCode.reads_readFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:45:39.851044+00:00
-- url     : https://prove2.me/theorems/6d77c6db-7dfe-4c9b-853c-d8cc6f4b561c
-- title:
--   Free Code: reads read Free
-- statement:
--   `readFree` reads the code.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Reader.lean#L158-L160
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FreeCode/Reader.lean#L158-L160

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_9f.hex_4f.Def_FreeCode_Code
import Mathlib.Tactic
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
set_option autoImplicit false
section
section
section
open FreeCode
open Groundwork Groundwork.Prog Groundwork.Decode
open Sat3 (Lit CNF slot)

theorem FreeCode.reads_readFree : Reads readFree := by sorry
