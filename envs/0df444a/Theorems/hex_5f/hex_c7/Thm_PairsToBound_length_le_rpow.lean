-- Prove2me | Theorems.hex_5f.hex_c7.Thm_PairsToBound_length_le_rpow
-- name    : PairsToBound.length_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:22:59.282455+00:00
-- url     : https://prove2.me/theorems/5fc7634f-9b7a-4470-89aa-f2ab2db879a0
-- title:
--   Pairs To Bound: length le rpow
-- statement:
--   A code of length len with len + 1 ≤ (n+2)^(5k) has len + 1 ≤ 2^{10·X}, X = k²·n·log log n/√(log
--   n), for k ≥ 1 and n ≥ 4.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/Arith.lean#L222-L232
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/PairsToBound/Arith.lean#L222-L232

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_79.hex_3f.Def_VariableBound_Printed_VariablesA_StepSparsify
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_d8.hex_3a.Def_PairsToBound_Arith
set_option autoImplicit false
section
section
open PairsToBound
open MainTheoremForms VariableBound.Paper

theorem PairsToBound.length_le_rpow {k n len : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n) (hlen : len + 1 ≤ (n + 2) ^ (5 * k)) : ((len + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((10 : ℕ) : ℝ) * expN k n) := by sorry
