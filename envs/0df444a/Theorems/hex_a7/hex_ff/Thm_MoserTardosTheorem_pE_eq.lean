-- Prove2me | Theorems.hex_a7.hex_ff.Thm_MoserTardosTheorem_pE_eq
-- name    : MoserTardosTheorem.pE_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:37:22.065568+00:00
-- url     : https://prove2.me/theorems/a7ffbbe5-ffa9-469c-9d5b-6644924e7a51
-- title:
--   Moser Tardos Theorem: p E eq
-- statement:
--   The Moser Tardos Theorem construction uses the p E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L168-L169
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L168-L169

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}

theorem MoserTardosTheorem.pE_eq {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (Q : κ → α → ℝ) (f : (κ → α) → ℝ) :
    pE Q f = Pseudorandom.pE Q f := by sorry
