-- Prove2me | Theorems.hex_4e.hex_c8.Thm_MoserTardos_Pseudorandom_pProb_equiv
-- name    : MoserTardos.Pseudorandom.pProb_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:15:01.958379+00:00
-- url     : https://prove2.me/theorems/4ec83d4c-e30d-4363-a3bf-d4bcd45c49a6
-- title:
--   Pseudorandom: p Prob equiv
-- statement:
--   The Pseudorandom construction uses the p Prob equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L265-L269
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L265-L269

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

theorem MoserTardos.Pseudorandom.pProb_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (S : (ι → α) → Prop) :
    pProb P S = pProb (fun j => P (e.symm j)) (fun ω' => S (ω' ∘ e)) := by sorry

alias «Pseudorandom».«pProb_equiv» := MoserTardos.Pseudorandom.pProb_equiv
