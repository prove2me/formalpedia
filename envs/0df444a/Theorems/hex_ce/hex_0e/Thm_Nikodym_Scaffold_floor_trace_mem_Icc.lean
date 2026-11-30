-- Prove2me | Theorems.hex_ce.hex_0e.Thm_Nikodym_Scaffold_floor_trace_mem_Icc
-- name    : Nikodym.Scaffold.floor_trace_mem_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:33.881144+00:00
-- url     : https://prove2.me/theorems/ce0e21f7-1466-5066-a1c5-c8393fed33a6
-- title:
--   Scaffold: floor trace mem Icc
-- statement:
--   Blueprint C01: the trace of an element of the box of radius `T` lies in
--   `Finset.Icc (-⌊n * T⌋) ⌊n * T⌋`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L47-L58
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L47-L58

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.floor_trace_mem_Icc (h : Scaffold b σ φ K₀ K₁) {T : ℝ} {x : R}
    (hx : ∀ i, |σ i x| ≤ T) :
    ⌊trace σ x⌋ ∈ Finset.Icc (-⌊(Fintype.card ι : ℝ) * T⌋) ⌊(Fintype.card ι : ℝ) * T⌋ := by sorry
