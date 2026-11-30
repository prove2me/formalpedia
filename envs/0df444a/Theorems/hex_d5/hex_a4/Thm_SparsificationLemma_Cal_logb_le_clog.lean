-- Prove2me | Theorems.hex_d5.hex_a4.Thm_SparsificationLemma_Cal_logb_le_clog
-- name    : SparsificationLemma.Cal.logb_le_clog
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:23:12.399789+00:00
-- url     : https://prove2.me/theorems/d5a4978e-8878-4b16-92bd-a16c0609bea0
-- title:
--   Cal: logb le clog
-- statement:
--   For a rational x > 0: log₂ x ≤ `Nat.clog 2 ⌈x⌉₊`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Cal/Alpha.lean#L33-L40
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Cal/Alpha.lean#L33-L40

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_b5.Def_SparsificationLemma_Cal_Defs
import Definitions.hex_95.hex_50.Def_SparsificationLemma_Cal_Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Cal

theorem SparsificationLemma.Cal.logb_le_clog {x : ℚ} (hx : 0 < x) : Real.logb 2 (x : ℝ) ≤ (Nat.clog 2 ⌈x⌉₊ : ℝ) := by sorry
