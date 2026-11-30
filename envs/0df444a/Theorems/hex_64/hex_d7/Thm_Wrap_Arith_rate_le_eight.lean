-- Prove2me | Theorems.hex_64.hex_d7.Thm_Wrap_Arith_rate_le_eight
-- name    : Wrap.Arith.rate_le_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:03:31.596205+00:00
-- url     : https://prove2.me/theorems/64d7299b-d413-4e4d-8501-ba778e7e5da4
-- title:
--   Arith: rate le eight
-- statement:
--   The rate is at most 8.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Wrap/ArithRate.lean#L68-L72
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/Wrap/ArithRate.lean#L68-L72

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_9d.Def_MainTheoremFormsStatement
import Definitions.hex_a2.hex_3c.Def_Wrap_Arith
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_a7.hex_9f.Def_Wrap_ArithRate
set_option autoImplicit false
section
section
open Wrap
open MainTheoremForms
open Wrap.Arith

theorem Wrap.Arith.rate_le_eight (n : ℕ) : SatK.rN 1 (1 / 2) n ≤ 8 := by sorry
