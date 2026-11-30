-- Prove2me | Theorems.hex_bf.hex_13.Thm_MoserTardosTheorem_expected_totalCount_le
-- name    : MoserTardosTheorem.expected_totalCount_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:48.767884+00:00
-- url     : https://prove2.me/theorems/bf13b991-c46c-48bb-a4cc-e81eb4f5b9c8
-- title:
--   Moser Tardos Theorem: expected total Count le
-- statement:
--   The expected total number of resamplings among the first `t` steps is at most
--   `∑ j, x j / (1 - x j)`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L189-L196
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L189-L196

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_c4.hex_a2.Thm_MoserTardos_Inst_expected_totalCount_le

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]

theorem MoserTardosTheorem.expected_totalCount_le (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) (t : ℕ) :
    pE (tableLaw P t) (fun T => (totalCount vbl ev (extend a₀ T) t : ℝ)) ≤
      ∑ j, x j / (1 - x j) := by sorry
