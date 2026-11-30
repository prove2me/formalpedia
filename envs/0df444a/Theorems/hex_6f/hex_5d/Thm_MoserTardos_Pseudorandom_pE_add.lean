-- Prove2me | Theorems.hex_6f.hex_5d.Thm_MoserTardos_Pseudorandom_pE_add
-- name    : MoserTardos.Pseudorandom.pE_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:48:12.326053+00:00
-- url     : https://prove2.me/theorems/6f5d931d-917c-5e26-a1ac-7e513203abd4
-- title:
--   Pseudorandom: p E add
-- statement:
--   The Pseudorandom construction uses the p E add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L57-L60
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L57-L60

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

theorem MoserTardos.Pseudorandom.pE_add (f g : (ι → α) → ℝ) : pE P (fun ω => f ω + g ω) = pE P f + pE P g := by sorry

alias «Pseudorandom».«pE_add» := MoserTardos.Pseudorandom.pE_add
