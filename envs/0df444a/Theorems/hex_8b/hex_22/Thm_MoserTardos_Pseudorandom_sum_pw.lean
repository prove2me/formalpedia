-- Prove2me | Theorems.hex_8b.hex_22.Thm_MoserTardos_Pseudorandom_sum_pw
-- name    : MoserTardos.Pseudorandom.sum_pw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:10.361867+00:00
-- url     : https://prove2.me/theorems/8b22a390-f0b3-43e8-a2e0-3b2f1ec5344c
-- title:
--   Pseudorandom: sum pw
-- statement:
--   The Pseudorandom construction uses the sum pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L48-L51
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L48-L51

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

theorem MoserTardos.Pseudorandom.sum_pw (hP : IsPMF P) : ∑ ω, pw P ω = 1 := by sorry

alias «Pseudorandom».«sum_pw» := MoserTardos.Pseudorandom.sum_pw
