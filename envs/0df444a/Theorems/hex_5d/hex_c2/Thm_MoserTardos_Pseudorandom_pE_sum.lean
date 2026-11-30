-- Prove2me | Theorems.hex_5d.hex_c2.Thm_MoserTardos_Pseudorandom_pE_sum
-- name    : MoserTardos.Pseudorandom.pE_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:37.506522+00:00
-- url     : https://prove2.me/theorems/5dc25027-5ffd-4ca2-b575-d62995cd69b9
-- title:
--   Pseudorandom: p E sum
-- statement:
--   The Pseudorandom construction uses the p E sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L76-L80
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L76-L80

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

theorem MoserTardos.Pseudorandom.pE_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → α) → ℝ) :
    pE P (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, pE P (f k) := by sorry

alias «Pseudorandom».«pE_sum» := MoserTardos.Pseudorandom.pE_sum
