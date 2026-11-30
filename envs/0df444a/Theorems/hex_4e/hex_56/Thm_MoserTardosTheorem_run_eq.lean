-- Prove2me | Theorems.hex_4e.hex_56.Thm_MoserTardosTheorem_run_eq
-- name    : MoserTardosTheorem.run_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:41:44.959436+00:00
-- url     : https://prove2.me/theorems/4e56d3bf-2ae1-450e-847b-785813160fa5
-- title:
--   Moser Tardos Theorem: run eq
-- statement:
--   The Moser Tardos Theorem construction uses the run eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L129-L144
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L129-L144

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}

theorem MoserTardosTheorem.run_eq (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    (T : ι → ℕ → α) : ∀ t, run vbl ev T t =
      (((inst vbl ev hdep).run T t).val, ((inst vbl ev hdep).run T t).cnt)
  := by sorry
