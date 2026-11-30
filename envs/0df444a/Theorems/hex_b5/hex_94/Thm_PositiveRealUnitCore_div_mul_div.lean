-- Prove2me | Theorems.hex_b5.hex_94.Thm_PositiveRealUnitCore_div_mul_div
-- name    : PositiveRealUnitCore.div_mul_div
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:46:20.090081+00:00
-- url     : https://prove2.me/theorems/b594f8a5-f9b5-4fea-81d8-19ef099ec9df
-- title:
--   Unit ratios compose through an intermediate unit
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. For $x,y,z\in U$, each quotient denotes a nonnegative-real unit ratio.
--
--   $$
--   (x/y)(y/z)=x/z.
--   $$
--
--   This permits successive conversion factors to be combined into the direct conversion factor.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L94-L99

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

theorem PositiveRealUnitCore.div_mul_div (x y z : U) : (x / y : NNReal) * (y / z) = x / z := by sorry
