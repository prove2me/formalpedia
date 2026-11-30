-- Prove2me | Theorems.hex_5d.hex_db.Thm_GeneralPieces_Series_cf_neg
-- name    : GeneralPieces.Series.cf_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T15:16:57.164539+00:00
-- url     : https://prove2.me/theorems/5ddba11d-bf44-4c3d-a989-f12a36e28ecd
-- title:
--   Series: cf neg
-- statement:
--   The Series construction uses the cf neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Series/Rings.lean#L60-L60
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/GeneralPieces/Series/Rings.lean#L60-L60

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Definitions.hex_01.hex_49.Def_GeneralPieces_Series_Rings
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Series
open LaurentPolynomial

theorem GeneralPieces.Series.cf_neg (f : S) (x y : ℤ) : cf (-f) x y = -cf f x y := by sorry

attribute [defeq] GeneralPieces.Series.cf_neg
