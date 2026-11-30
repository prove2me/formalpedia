-- Prove2me | Theorems.hex_56.hex_ff.Thm_mid_point_Icc
-- name    : mid_point_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:09:22.478125+00:00
-- url     : https://prove2.me/theorems/56ff99ae-1be9-5f29-95fc-7a17a6b3026b
-- title:
--   mid point Icc: mid point Icc
-- statement:
--   For any two natural numbers `i n : ℕ` with `n > 0`, we have that
--   `(2i+1)/(2n)` is contained in the interval `[i/n, (i+1)/n]`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L20-L24
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L20-L24

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
set_option autoImplicit true
universe u
open scoped unitInterval

theorem mid_point_Icc {i n : ℕ} (hn : n > 0) :
    (2 * i + 1 : ℝ)/(2 * n : ℝ) ∈ Set.Icc ((i:ℝ)/(n:ℝ)) ((i+1:ℝ)/(n:ℝ)) := by sorry
