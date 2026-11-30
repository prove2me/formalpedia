-- Prove2me | Theorems.hex_7d.hex_6a.Thm_ClauseBound_ParityChecks_Params_Big_t_pos
-- name    : ClauseBound.ParityChecks.Params.Big.t_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:39:28.676459+00:00
-- url     : https://prove2.me/theorems/7d6af21f-d4f8-481b-a0af-73ef7465f10d
-- title:
--   Big: t pos
-- statement:
--   The Big construction uses the t pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/Params.lean#L186-L187
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/ParityChecks/Params.lean#L186-L187

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_88.hex_59.Def_ClauseBound_Rec_Few
import Definitions.hex_20.hex_5c.Def_ClauseBound_ParityChecks_Params
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks
open Finset _root_.ParityChecks
open Params
open ClauseBound.ParityChecks.Params
open ClauseBound.ParityChecks.Params.Big
variable {c n Δ m ℓ t : ℕ} (b : Big c n Δ m ℓ t)
include b

theorem ClauseBound.ParityChecks.Params.Big.t_pos : 1 ≤ t := by sorry
