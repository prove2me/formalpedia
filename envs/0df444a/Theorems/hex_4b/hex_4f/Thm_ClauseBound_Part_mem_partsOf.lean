-- Prove2me | Theorems.hex_4b.hex_4f.Thm_ClauseBound_Part_mem_partsOf
-- name    : ClauseBound.Part.mem_partsOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:32:12.663274+00:00
-- url     : https://prove2.me/theorems/4b4fcc9e-9855-4d20-982b-5b07f176efb2
-- title:
--   Part: mem parts Of
-- statement:
--   The members of `partsOf E` are the nonincreasing lists of positive integers with sum E.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Part/ListP.lean#L204-L210
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ClauseBound/Part/ListP.lean#L204-L210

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
import Definitions.hex_a2.hex_c9.Def_ClauseBound_Part_ListP
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Part
open Finset Partitions
open ListP

theorem ClauseBound.Part.mem_partsOf {E : ℕ} {L : List ℕ} : L ∈ partsOf E ↔ L.sum = E ∧ (∀ n ∈ L, 1 ≤ n) ∧ L.Pairwise (· ≥ ·) := by sorry
