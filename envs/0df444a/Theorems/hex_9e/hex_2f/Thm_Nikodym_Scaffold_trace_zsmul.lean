-- Prove2me | Theorems.hex_9e.hex_2f.Thm_Nikodym_Scaffold_trace_zsmul
-- name    : Nikodym.Scaffold.trace_zsmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:52.240701+00:00
-- url     : https://prove2.me/theorems/9e2f8139-6958-5bdb-8859-7dc57e472e88
-- title:
--   Scaffold: trace zsmul
-- statement:
--   Blueprint S02: the trace is `ℤ`-linear.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L191-L192
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L191-L192

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.trace_zsmul (z : ℤ) (x : R) : trace σ (z • x) = z * trace σ x := by sorry
