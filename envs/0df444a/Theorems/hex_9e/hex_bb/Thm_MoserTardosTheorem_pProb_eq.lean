-- Prove2me | Theorems.hex_9e.hex_bb.Thm_MoserTardosTheorem_pProb_eq
-- name    : MoserTardosTheorem.pProb_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:52:16.083476+00:00
-- url     : https://prove2.me/theorems/9ebbd038-4a06-473f-8d6d-13ae80073991
-- title:
--   Moser Tardos Theorem: p Prob eq
-- statement:
--   The Moser Tardos Theorem construction uses the p Prob eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L171-L172
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L171-L172

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}

theorem MoserTardosTheorem.pProb_eq {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (Q : κ → α → ℝ)
    (S : (κ → α) → Prop) : pProb Q S = Pseudorandom.pProb Q S := by sorry
