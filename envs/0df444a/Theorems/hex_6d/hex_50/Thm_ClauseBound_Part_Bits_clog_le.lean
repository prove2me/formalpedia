-- Prove2me | Theorems.hex_6d.hex_50.Thm_ClauseBound_Part_Bits_clog_le
-- name    : ClauseBound.Part.Bits.clog_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T16:36:46.959478+00:00
-- url     : https://prove2.me/theorems/6d5069fb-19e1-438a-8dcf-2cc451b04c91
-- title:
--   Bits: clog le
-- statement:
--   If log₂ r ≤ y then ⌈log₂ r⌉ ≤ y + 1.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Part/Bits.lean#L184-L188
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Part/Bits.lean#L184-L188

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic
import Definitions.hex_80.hex_08.Def_PartitionStatement
import Definitions.hex_25.hex_ae.Def_ClauseBound_Part_Rec
import Definitions.hex_54.hex_18.Def_ClauseBound_Part_Bits
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Part ClauseBound.Part.Bits
open Finset Partitions Real

theorem ClauseBound.Part.Bits.clog_le {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : logb 2 r ≤ y) : (Nat.clog 2 r : ℝ) ≤ y + 1 := by sorry
