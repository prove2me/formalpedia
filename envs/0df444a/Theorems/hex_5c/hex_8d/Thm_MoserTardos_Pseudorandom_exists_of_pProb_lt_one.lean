-- Prove2me | Theorems.hex_5c.hex_8d.Thm_MoserTardos_Pseudorandom_exists_of_pProb_lt_one
-- name    : MoserTardos.Pseudorandom.exists_of_pProb_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:23:33.238569+00:00
-- url     : https://prove2.me/theorems/5c8d18b8-69a5-4739-b4d0-3534d0bc700f
-- title:
--   Pseudorandom: exists of p Prob lt one
-- statement:
--   If an event has probability `< 1`, some outcome of positive weight avoids it.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L175-L188
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L175-L188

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

theorem MoserTardos.Pseudorandom.exists_of_pProb_lt_one (hP : IsPMF P) {S : (ι → α) → Prop} (h : pProb P S < 1) :
    ∃ ω, 0 < pw P ω ∧ ¬ S ω := by sorry

alias «Pseudorandom».«exists_of_pProb_lt_one» := MoserTardos.Pseudorandom.exists_of_pProb_lt_one
