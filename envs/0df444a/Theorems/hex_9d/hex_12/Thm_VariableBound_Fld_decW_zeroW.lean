-- Prove2me | Theorems.hex_9d.hex_12.Thm_VariableBound_Fld_decW_zeroW
-- name    : VariableBound.Fld.decW_zeroW
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:39:44.301973+00:00
-- url     : https://prove2.me/theorems/9d12da82-466a-475e-aaee-1baaaa1df04e
-- title:
--   Fld: dec W zero W
-- statement:
--   The word 0 stands for the residue 0.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Field/Search.lean#L34-L34
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Field/Search.lean#L34-L34

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_dd.hex_11.Def_VariableBound_Field_Ring
import Definitions.hex_fc.hex_6a.Def_VariableBound_Field_Quot
import Definitions.hex_b6.hex_31.Def_VariableBound_Field_Transfer
import Definitions.hex_f9.hex_ae.Def_VariableBound_Field_Search
set_option autoImplicit false
section
section
open VariableBound VariableBound.Fld
open Polynomial

theorem VariableBound.Fld.decW_zeroW (g : List Bool) : decW g (zeroW g) = 0 := by sorry
