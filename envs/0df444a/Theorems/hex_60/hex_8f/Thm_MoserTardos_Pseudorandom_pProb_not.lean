-- Prove2me | Theorems.hex_60.hex_8f.Thm_MoserTardos_Pseudorandom_pProb_not
-- name    : MoserTardos.Pseudorandom.pProb_not
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:04.25453+00:00
-- url     : https://prove2.me/theorems/608fcbe6-c147-41c7-b336-c6e481d095d8
-- title:
--   Pseudorandom: p Prob not
-- statement:
--   The Pseudorandom construction uses the p Prob not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L164-L172
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L164-L172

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

theorem MoserTardos.Pseudorandom.pProb_not (hP : IsPMF P) (S : (ι → α) → Prop) :
    pProb P (fun ω => ¬ S ω) = 1 - pProb P S := by sorry

alias «Pseudorandom».«pProb_not» := MoserTardos.Pseudorandom.pProb_not
