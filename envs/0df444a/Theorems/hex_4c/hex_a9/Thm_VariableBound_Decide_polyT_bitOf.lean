-- Prove2me | Theorems.hex_4c.hex_a9.Thm_VariableBound_Decide_polyT_bitOf
-- name    : VariableBound.Decide.polyT_bitOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:46:25.434574+00:00
-- url     : https://prove2.me/theorems/4ca99114-64ca-4842-a894-5f3096c79d03
-- title:
--   Decide: poly T bit Of
-- statement:
--   «Some bit is 1» is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Paper/Decide.lean#L75-L77
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Paper/Decide.lean#L75-L77

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3a.hex_58.Def_UniformInKStatement
import Definitions.hex_9b.hex_3b.Def_CountKSatRate_Interfaces
import Definitions.hex_81.hex_98.Def_UniformInK_Top_End
import Definitions.hex_1f.hex_69.Def_ClauseBound_Both_End
import Definitions.hex_e3.hex_d1.Def_VariableBound_Paper_Decide
set_option autoImplicit false
section
section
open VariableBound VariableBound.Decide
open Groundwork Turing PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Both.End UniformInK.End

theorem VariableBound.Decide.polyT_bitOf : PolyT bitOf := by sorry
