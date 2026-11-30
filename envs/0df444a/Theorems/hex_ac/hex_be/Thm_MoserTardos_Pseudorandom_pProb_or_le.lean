-- Prove2me | Theorems.hex_ac.hex_be.Thm_MoserTardos_Pseudorandom_pProb_or_le
-- name    : MoserTardos.Pseudorandom.pProb_or_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:13:28.858503+00:00
-- url     : https://prove2.me/theorems/acbe3e34-d353-41cb-84f9-cd5b2d410f7b
-- title:
--   Pseudorandom: p Prob or le
-- statement:
--   The Pseudorandom construction uses the p Prob or le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L156-L162
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L156-L162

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

theorem MoserTardos.Pseudorandom.pProb_or_le (hP : IsPMF P) (S T : (ι → α) → Prop) :
    pProb P (fun ω => S ω ∨ T ω) ≤ pProb P S + pProb P T := by sorry

alias «Pseudorandom».«pProb_or_le» := MoserTardos.Pseudorandom.pProb_or_le
