-- Prove2me | Theorems.hex_ca.hex_22.Thm_PositiveRealUnitCore_div_symm
-- name    : PositiveRealUnitCore.div_symm
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:46.477773+00:00
-- url     : https://prove2.me/theorems/ca220e2a-e227-5dca-8aee-07f7624cd00b
-- title:
--   Reversing a unit ratio takes its reciprocal
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. For units $x,y\in U$, division in $U$ returns a nonnegative real ratio.
--
--   $$
--   x/y=(y/x)^{-1}.
--   $$
--
--   This recovers the reverse conversion factor from the forward conversion factor.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L89-L92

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

theorem PositiveRealUnitCore.div_symm (x y : U) : x / y = (y / x : NNReal)⁻¹ := by sorry
