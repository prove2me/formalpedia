-- Prove2me | Theorems.hex_9d.hex_59.Thm_Dimension_extend_exponent_apply
-- name    : Dimension.extend_exponent_apply
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:43:37.913125+00:00
-- url     : https://prove2.me/theorems/9d59aa08-2495-4d49-8aa9-64a1097a3bdb
-- title:
--   An injective basis extension preserves each original exponent
-- statement:
--   Let $B$ and $B'$ carry dimension-exponent representations. Assume $B$ is finite, equality in $B'$ is decidable, and $f:B\to B'$ is injective. Write $e_b(D)$ for the exponent of a dimension $D$ at basis element $b$. Let $\operatorname{extend}_f D$ be the extension that sums exponents over the fibers of $f$. For any dimension $D$ on $B$ and $b\in B$,
--
--   $$
--   e_{f(b)}\bigl(\operatorname{extend}_f D\bigr)=e_b(D).
--   $$
--
--   This permits dimensions to be expressed in a larger basis while preserving each original exponent.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/Dimension.lean#L188-L194

import Definitions.hex_65.hex_46.Def_Physlib_Units_Dimension
import Definitions.hex_41.hex_66.Def_Physlib_Units_Exponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Ring.Rat

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Dimension

In this module we define the type `Dimension` which carries the dimension
of a physical quantity.

A `Dimension B` is parameterised by a *basis* `B` of base dimensions equipped with a
`DimensionBasis` representation. Each representation is additively equivalent to assigning an
`Exponent` to every base dimension `b : B`. The parameterisation is purely in
the dimensional *algebra*: `Dimension B` is a `CommGroup` for every represented basis `B`
(multiplication adds exponents, inversion negates them), so quantities can be typed by
dimensions over any basis. The commutative-group, `Exponent`- and `ℚ`-power structures, decidable
equality (`DecidableEq`), the base vectors `single b`, and the change-of-basis map
`extend` are all generic in `B`.

PhysLib's default basis is `LTMCTDimensionBase` — length, time, mass, charge,
temperature — whose projections and named generators (`L𝓭`, `T𝓭`, …) live in
`Physlib.Units.LTMCTDimensionBase`. It is *charge*-based with five generators, so it
is **not** the SI/ISQ base-quantity set; the ISQ set is `ISQDimensionBase`, and other
systems (Gaussian–CGS, natural units, …) are equally expressible as `Dimension B` for
a suitable basis `B`.

-/

/-!

## Defining dimensions

-/

open Dimension

variable {B : Type} [DimensionBasis B]

theorem Dimension.extend_exponent_apply {B' : Type} [DimensionBasis B'] [Fintype B] [DecidableEq B']
    {f : B → B'} (hf : Function.Injective f) (d : Dimension B) (b : B) :
    (extend f d).exponent (f b) = d.exponent b := by sorry
