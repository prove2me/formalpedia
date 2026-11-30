-- Prove2me | Theorems.hex_aa.hex_e9.Thm_Groundwork_Decode_length_enc_succ_le
-- name    : Groundwork.Decode.length_enc_succ_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:20:59.657066+00:00
-- url     : https://prove2.me/theorems/aae9a44a-24db-46c2-a41b-bab6e81d863f
-- title:
--   Decode: length enc succ le
-- statement:
--   The code is polynomially long.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L180-L186
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/StepMachines/Prog/Decode.lean#L180-L186

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ea.hex_61.Def_ThreeSatStatement
import Definitions.hex_c5.hex_aa.Def_StepMachines_Prog_Chunks
import Mathlib.Data.Nat.Size
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
set_option autoImplicit false
section
open Groundwork Groundwork.Decode
open Sat3

theorem Groundwork.Decode.length_enc_succ_le {n : ℕ} {φ : CNF n} (h : Is3CNF φ) : (enc φ).length + 1 ≤ 25 * (n + 2) ^ 4 := by sorry
