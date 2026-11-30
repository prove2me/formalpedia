-- Prove2me | Theorems.hex_b5.hex_b9.Thm_MoserTardos_Pseudorandom_pE_nonneg
-- name    : MoserTardos.Pseudorandom.pE_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:24.746769+00:00
-- url     : https://prove2.me/theorems/b5b9d6fd-a7b9-4602-b602-ef51cd1913da
-- title:
--   Pseudorandom: p E nonneg
-- statement:
--   The Pseudorandom construction uses the p E nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L94-L96
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L94-L96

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

theorem MoserTardos.Pseudorandom.pE_nonneg (hP : IsPMF P) {f : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pE P f := by sorry

alias «Pseudorandom».«pE_nonneg» := MoserTardos.Pseudorandom.pE_nonneg
