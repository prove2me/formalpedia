-- Prove2me | Theorems.hex_c0.hex_be.Thm_MoserTardos_Pseudorandom_pProb_eq_pE
-- name    : MoserTardos.Pseudorandom.pProb_eq_pE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:26.394919+00:00
-- url     : https://prove2.me/theorems/c0be0556-d2de-4d6a-9040-9c9885566de6
-- title:
--   Pseudorandom: p Prob eq p E
-- statement:
--   A probability is the expectation of any indicator function of the event.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L205-L212
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L205-L212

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

theorem MoserTardos.Pseudorandom.pProb_eq_pE (S : (ι → α) → Prop) (g : (ι → α) → ℝ) (h1 : ∀ ω, S ω → g ω = 1)
    (h0 : ∀ ω, ¬ S ω → g ω = 0) : pProb P S = pE P g := by sorry

alias «Pseudorandom».«pProb_eq_pE» := MoserTardos.Pseudorandom.pProb_eq_pE
