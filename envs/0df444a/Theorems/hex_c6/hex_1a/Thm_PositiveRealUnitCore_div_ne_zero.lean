-- Prove2me | Theorems.hex_c6.hex_1a.Thm_PositiveRealUnitCore_div_ne_zero
-- name    : PositiveRealUnitCore.div_ne_zero
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:48.761393+00:00
-- url     : https://prove2.me/theorems/c61ab45c-fd97-5b89-bf01-ea363d789b4a
-- title:
--   A ratio of two units is nonzero
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. For units $x,y\in U$, division in $U$ returns a nonnegative real ratio.
--
--   $$
--   x/y\ne 0.
--   $$
--
--   This permits cancellation of conversion factors within the nonnegative reals.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L79-L81

import Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2026 Hirotaka Monya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Hirotaka Monya
-/

/-!
# A. Shared arithmetic for positive-real unit types

`PositiveRealUnitCore` records a unit magnitude and its inverse construction.
Each concrete unit declares this instance explicitly and keeps its own structure.
The inhabited and same-type division instances, rescaling operation, and arithmetic
laws are provided generically. No command or type-specific lemma wrappers are needed.

The arithmetic is adapted from the existing unit modules by Joseph Tooby-Smith.
This interface describes an individual unit type, independently of the selection
and combination of units by `UnitMagnitudeCatalog` and `UnitSystem`.
-/

open NNReal

/-!
## A.1. Representation and instances
-/

open PositiveRealUnitCore

variable {U : Type} [PositiveRealUnitCore U]

/-!
## A.2. Unit ratios
-/

theorem PositiveRealUnitCore.div_ne_zero (x y : U) : x / y ≠ (0 : NNReal) := by sorry
