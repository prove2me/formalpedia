-- Prove2me | Theorems.hex_7d.hex_5f.Thm_MoserTardos_Pseudorandom_pE_prod
-- name    : MoserTardos.Pseudorandom.pE_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:19.995921+00:00
-- url     : https://prove2.me/theorems/7d5f0d46-83de-4b2b-bb9c-cefd988a2aa6
-- title:
--   Pseudorandom: p E prod
-- statement:
--   Expectation of a product of functions of distinct coordinates (independence).
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L99-L104
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L99-L104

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

theorem MoserTardos.Pseudorandom.pE_prod (g : ι → α → ℝ) :
    pE P (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, P i a * g i a := by sorry

alias «Pseudorandom».«pE_prod» := MoserTardos.Pseudorandom.pE_prod
