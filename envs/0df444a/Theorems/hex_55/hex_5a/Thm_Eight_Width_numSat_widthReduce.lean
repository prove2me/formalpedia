-- Prove2me | Theorems.hex_55.hex_5a.Thm_Eight_Width_numSat_widthReduce
-- name    : Eight.Width.numSat_widthReduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:10:24.989274+00:00
-- url     : https://prove2.me/theorems/555a906d-6487-4cec-8c2e-7363487e567c
-- title:
--   Width: num Sat width Reduce
-- statement:
--   The number of satisfying assignments is kept.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/Width.lean#L388-L400
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/Width.lean#L388-L400

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_5a.Def_Eight_Cor_WidthDefs
import Mathlib.Tactic
import Definitions.hex_4c.hex_46.Def_Eight_Cor_Width
set_option autoImplicit false
section
section
open Eight Eight.Width
open Sat3 (Lit CNF)
variable {V : Type}
variable {n : ℕ}

theorem Eight.Width.numSat_widthReduce (φ : CNF n) : SatK.numSat (widthReduce φ) = SatK.numSat φ := by sorry
