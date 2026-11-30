-- Prove2me | Theorems.hex_6f.hex_f2.Thm_OccurM_one_le_lg_rpow
-- name    : OccurM.one_le_lg_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:08:45.685495+00:00
-- url     : https://prove2.me/theorems/6ff2bc1d-d640-416f-b705-fd40f7333532
-- title:
--   Occur M: one le lg rpow
-- statement:
--   (log m)^α ≥ 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/OccurM/Arith.lean#L60-L60
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/OccurM/Arith.lean#L60-L60

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f4.hex_aa.Def_ClausesOccurStatement
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_db.hex_42.Def_VariableBound_Paper_Rename_Time
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_8f.hex_5d.Def_OccurM_Arith
set_option autoImplicit false
section
section
open OccurM
open MainTheoremForms ClausesOccur VariableBound.Paper
variable {α : ℝ} {k m : ℕ}

theorem OccurM.one_le_lg_rpow (h0 : 0 ≤ α) (hm : 2 ≤ m) : 1 ≤ lg m ^ α := by sorry
