-- Prove2me | Theorems.hex_a8.hex_13.Thm_P2M_MoserTardosTheorem_count_eq__28b7bb3b3da7
-- name    : P2M_MoserTardosTheorem_count_eq__28b7bb3b3da7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:43:35.840627+00:00
-- url     : https://prove2.me/theorems/a8137192-3b50-4503-b6fb-1f77e64f8386
-- title:
--   P2 M Moser Tardos Theorem count eq  28b7bb3b3da7: P2 M Moser Tardos Theorem count eq  28b7bb3b3da7
-- statement:
--   The P2 M Moser Tardos Theorem count eq  28b7bb3b3da7 construction uses the P2 M Moser Tardos Theorem count eq  28b7bb3b3da7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L154-L159
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L154-L159

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}

theorem P2M_MoserTardosTheorem_count_eq__28b7bb3b3da7 (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')) :
    count vbl ev = (inst vbl ev hdep).count := by sorry

alias «MoserTardosTheorem».«count_eq'» := P2M_MoserTardosTheorem_count_eq__28b7bb3b3da7
