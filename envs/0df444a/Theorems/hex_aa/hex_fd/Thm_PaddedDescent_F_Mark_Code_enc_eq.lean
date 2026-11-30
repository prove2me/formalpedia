-- Prove2me | Theorems.hex_aa.hex_fd.Thm_PaddedDescent_F_Mark_Code_enc_eq
-- name    : PaddedDescent.F.Mark.Code.enc_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:41:07.466989+00:00
-- url     : https://prove2.me/theorems/aafd953d-4e9a-4dd9-b20a-d4acc99ce6c4
-- title:
--   Code: enc eq
-- statement:
--   The code is the codes of the blocks, laid end to end.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkCode.lean#L35-L35
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PaddedDescent/F/MarkCode.lean#L35-L35

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Theorems.hex_74.hex_b0.Thm_Groundwork_Decode_enc_eq
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Code
open Groundwork

theorem PaddedDescent.F.Mark.Code.enc_eq (β b : ℕ) (x : List Bool) : enc β b x = (List.range ((x.length + b - 1) / b)).flatMap (blkc β b x) := by sorry
