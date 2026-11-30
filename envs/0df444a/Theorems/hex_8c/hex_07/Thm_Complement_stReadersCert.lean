-- Prove2me | Theorems.hex_8c.hex_07.Thm_Complement_stReadersCert
-- name    : Complement.stReadersCert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:54:34.004687+00:00
-- url     : https://prove2.me/theorems/8c07e28a-46d0-4526-a188-c0431763ccad
-- title:
--   Complement: st Readers Cert
-- statement:
--   The two readers are polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Complement/Readers.lean#L71-L71
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/Complement/Readers.lean#L71-L71

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_06.hex_69.Def_Complement_Defs
import Definitions.hex_51.hex_bd.Def_Complement_Sets
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Mathlib.Tactic
import Definitions.hex_2e.hex_db.Def_Complement_Readers
set_option autoImplicit false
section
section
open Complement
open Groundwork Groundwork.Prog CountKSat GraphProblems

theorem Complement.stReadersCert : StReadersCert := by sorry
