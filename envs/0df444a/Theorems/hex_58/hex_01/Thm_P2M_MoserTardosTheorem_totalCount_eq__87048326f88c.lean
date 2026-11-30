-- Prove2me | Theorems.hex_58.hex_01.Thm_P2M_MoserTardosTheorem_totalCount_eq__87048326f88c
-- name    : P2M_MoserTardosTheorem_totalCount_eq__87048326f88c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:51:09.869743+00:00
-- url     : https://prove2.me/theorems/58011894-6d85-4e80-b0b9-5010dead9532
-- title:
--   P2 M Moser Tardos Theorem total Count eq  87048326f88c: P2 M Moser Tardos Theorem total Count eq  87048326f88c
-- statement:
--   The P2 M Moser Tardos Theorem total Count eq  87048326f88c construction uses the P2 M Moser Tardos Theorem total Count eq  87048326f88c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L161-L166
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L161-L166

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}

theorem P2M_MoserTardosTheorem_totalCount_eq__87048326f88c (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')) :
    totalCount vbl ev = (inst vbl ev hdep).totalCount := by sorry

alias «MoserTardosTheorem».«totalCount_eq'» := P2M_MoserTardosTheorem_totalCount_eq__87048326f88c
