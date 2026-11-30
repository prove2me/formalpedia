-- Prove2me | Theorems.hex_9b.hex_97.Thm_MoserTardos_Pseudorandom_pE_mono
-- name    : MoserTardos.Pseudorandom.pE_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:40:23.770413+00:00
-- url     : https://prove2.me/theorems/9b975d21-3d25-46bf-a475-ed81ae3c286c
-- title:
--   Pseudorandom: p E mono
-- statement:
--   The Pseudorandom construction uses the p E mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L82-L84
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L82-L84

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

theorem MoserTardos.Pseudorandom.pE_mono (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    pE P f ≤ pE P g := by sorry

alias «Pseudorandom».«pE_mono» := MoserTardos.Pseudorandom.pE_mono
