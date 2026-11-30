-- Prove2me | Theorems.hex_65.hex_5f.Thm_ClauseBound_Part_Lower_sum_inv_sq_le
-- name    : ClauseBound.Part.Lower.sum_inv_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:02:47.222601+00:00
-- url     : https://prove2.me/theorems/655f936a-43f6-471d-99f3-1b5e8e623bf8
-- title:
--   Lower: sum inv sq le
-- statement:
--   Σ_{k ≤ K} 1/k² ≤ π²/6.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Part/Lower.lean#L228-L229
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Part/Lower.lean#L228-L229

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_25.hex_ae.Def_ClauseBound_Part_Rec
import Definitions.hex_62.hex_34.Def_ClauseBound_Part_Lower
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Part
open Finset Partitions
open ClauseBound.Part.Lower

theorem ClauseBound.Part.Lower.sum_inv_sq_le (K : ℕ) : ∑ k ∈ Ioc 0 K, 1 / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by sorry
