-- Prove2me | Theorems.hex_4b.hex_5a.Thm_Eight_Width_holds_lift
-- name    : Eight.Width.holds_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:09:46.113996+00:00
-- url     : https://prove2.me/theorems/4b5a0b4d-393b-48a7-aca1-0be05cc8ea1d
-- title:
--   Width: holds lift
-- statement:
--   The Width construction uses the holds lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/Width.lean#L331-L332
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/Width.lean#L331-L332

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

theorem Eight.Width.holds_lift (N : ℕ) (φ : CNF n) (b : Fin (n + N) → Bool) : Holds b (lift N φ) ↔ Holds (fun i => b (Fin.castAdd N i)) φ := by sorry
