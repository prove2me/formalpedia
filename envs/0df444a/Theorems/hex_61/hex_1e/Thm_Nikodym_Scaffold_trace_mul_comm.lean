-- Prove2me | Theorems.hex_61.hex_1e.Thm_Nikodym_Scaffold_trace_mul_comm
-- name    : Nikodym.Scaffold.trace_mul_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:17.385453+00:00
-- url     : https://prove2.me/theorems/611ed426-ea48-4e3a-80bb-916e2cf3738b
-- title:
--   Scaffold: trace mul comm
-- statement:
--   Blueprint S02: the trace of a product is symmetric.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L211-L212
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L211-L212

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.trace_mul_comm (x y : R) : trace σ (x * y) = trace σ (y * x) := by sorry
