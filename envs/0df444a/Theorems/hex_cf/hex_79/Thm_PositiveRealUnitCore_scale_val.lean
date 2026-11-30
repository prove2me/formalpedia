-- Prove2me | Theorems.hex_cf.hex_79.Thm_PositiveRealUnitCore_scale_val
-- name    : PositiveRealUnitCore.scale_val
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:45:49.44179+00:00
-- url     : https://prove2.me/theorems/cf796181-9bc1-5c96-9ac0-f225f49b81ec
-- title:
--   The magnitude of a positively rescaled unit
-- statement:
--   Let $U$ be a unit type with a bijective representation by positive real magnitudes, and write $v(x)$ for the magnitude of $x\in U$. Let $r>0$ be a real scalar and let $\operatorname{scale}(r,x)$ be the positive rescaling of $x\in U$.
--
--   $$
--   v\bigl(\operatorname{scale}(r,x)\bigr)=r\,v(x).
--   $$
--
--   This evaluates rescaled units directly in the underlying real magnitude representation.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L115-L118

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

/-!
## A.3. Positive rescaling
-/

theorem PositiveRealUnitCore.scale_val (r : ℝ) (x : U) (hr : 0 < r) :
    val (scale r x hr) = r * val x := by sorry
