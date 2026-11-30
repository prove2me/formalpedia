-- Prove2me | Theorems.hex_c4.hex_a2.Thm_MoserTardos_Inst_expected_totalCount_le
-- name    : MoserTardos.Inst.expected_totalCount_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:01:38.25486+00:00
-- url     : https://prove2.me/theorems/c4a23cd9-6787-4d1e-81d2-322e9a1e06ba
-- title:
--   Inst: expected total Count le
-- statement:
--   The expected total number of resamplings among the first `t` steps is at most
--   `∑ j, x j / (1 - x j)`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L101-L108
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean#L101-L108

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

theorem MoserTardos.Inst.expected_totalCount_le (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k))
    (t : ℕ) :
    pE (tableLaw P t) (fun T => (I.totalCount (extend a₀ T) t : ℝ)) ≤
      ∑ j, x j / (1 - x j) := by sorry
