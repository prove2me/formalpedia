-- Prove2me | Theorems.hex_d4.hex_d9.Thm_MoserTardos_Pseudorandom_pE_sub
-- name    : MoserTardos.Pseudorandom.pE_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:31.755361+00:00
-- url     : https://prove2.me/theorems/d4d90b53-554e-4372-abf5-2f5371a6783d
-- title:
--   Pseudorandom: p E sub
-- statement:
--   The Pseudorandom construction uses the p E sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L62-L65
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L62-L65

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

theorem MoserTardos.Pseudorandom.pE_sub (f g : (ι → α) → ℝ) : pE P (fun ω => f ω - g ω) = pE P f - pE P g := by sorry

alias «Pseudorandom».«pE_sub» := MoserTardos.Pseudorandom.pE_sub
