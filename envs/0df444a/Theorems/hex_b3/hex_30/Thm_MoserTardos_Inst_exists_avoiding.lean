-- Prove2me | Theorems.hex_b3.hex_30.Thm_MoserTardos_Inst_exists_avoiding
-- name    : MoserTardos.Inst.exists_avoiding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:19:19.229056+00:00
-- url     : https://prove2.me/theorems/b330b01a-036d-4548-80c5-9811d7ee9a01
-- title:
--   Inst: exists avoiding
-- statement:
--   **The Lovász Local Lemma**, as a consequence: under its condition, some assignment avoids all
--   the events (it is found by the algorithm).
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L159-L178
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L159-L178

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}

theorem MoserTardos.Inst.exists_avoiding (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k)) :
    ∃ ω : ι → α, ∀ j, ¬ I.ev j ω := by sorry
