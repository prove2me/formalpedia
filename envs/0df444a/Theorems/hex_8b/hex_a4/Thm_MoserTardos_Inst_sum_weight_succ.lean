-- Prove2me | Theorems.hex_8b.hex_a4.Thm_MoserTardos_Inst_sum_weight_succ
-- name    : MoserTardos.Inst.sum_weight_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:57.936318+00:00
-- url     : https://prove2.me/theorems/8ba49201-a3b2-4822-9c91-f147b80e9e4f
-- title:
--   Inst: sum weight succ
-- statement:
--   The Galton–Watson recursion for the total weight.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L61-L75
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L61-L75

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.sum_weight_succ (p : Fin n → ℝ) (d : ℕ) (j : Fin n) :
    ∑ τ : I.Tr (d + 1) j, I.weight p (d + 1) j τ =
      p j * ∏ k : I.nbrIncl j, (1 + ∑ σ : I.Tr d k, I.weight p d k σ) := by sorry
