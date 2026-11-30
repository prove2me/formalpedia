-- Prove2me | Theorems.hex_8a.hex_1a.Thm_MoserTardos_Pseudorandom_pE_const
-- name    : MoserTardos.Pseudorandom.pE_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:40:51.096148+00:00
-- url     : https://prove2.me/theorems/8a1a8ba5-66db-4691-af1d-c3fbe67247c5
-- title:
--   Pseudorandom: p E const
-- statement:
--   The Pseudorandom construction uses the p E const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L53-L55
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L53-L55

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

theorem MoserTardos.Pseudorandom.pE_const (hP : IsPMF P) (c : ℝ) : pE P (fun _ => c) = c := by sorry

alias «Pseudorandom».«pE_const» := MoserTardos.Pseudorandom.pE_const
