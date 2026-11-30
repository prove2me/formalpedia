-- Prove2me | Theorems.hex_6c.hex_08.Thm_MoserTardos_Pseudorandom_pE_coord
-- name    : MoserTardos.Pseudorandom.pE_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:40.86894+00:00
-- url     : https://prove2.me/theorems/6c082dbd-c1c8-40ce-9949-f367335455b3
-- title:
--   Pseudorandom: p E coord
-- statement:
--   Expectation of a function of a single coordinate.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L107-L119
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L107-L119

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}

theorem MoserTardos.Pseudorandom.pE_coord (hP : IsPMF P) (i : ι) (g : α → ℝ) :
    pE P (fun ω => g (ω i)) = ∑ a, P i a * g a := by sorry

alias «Pseudorandom».«pE_coord» := MoserTardos.Pseudorandom.pE_coord
