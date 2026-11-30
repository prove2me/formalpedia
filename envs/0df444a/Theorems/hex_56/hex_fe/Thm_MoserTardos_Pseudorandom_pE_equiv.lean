-- Prove2me | Theorems.hex_56.hex_fe.Thm_MoserTardos_Pseudorandom_pE_equiv
-- name    : MoserTardos.Pseudorandom.pE_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:29.244836+00:00
-- url     : https://prove2.me/theorems/56fec787-b275-5441-b5a6-6c3741f1f480
-- title:
--   Pseudorandom: p E equiv
-- statement:
--   The Pseudorandom construction uses the p E equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L253-L263
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L253-L263

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

theorem MoserTardos.Pseudorandom.pE_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (f : (ι → α) → ℝ) :
    pE P f = pE (fun j => P (e.symm j)) (fun ω' => f (ω' ∘ e)) := by sorry

alias «Pseudorandom».«pE_equiv» := MoserTardos.Pseudorandom.pE_equiv
