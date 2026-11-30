-- Prove2me | Theorems.hex_89.hex_ce.Thm_MoserTardos_Inst_weight_eq_prod
-- name    : MoserTardos.Inst.weight_eq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:38:23.879704+00:00
-- url     : https://prove2.me/theorems/89ce9f95-b975-4d2c-a8b5-39ffae45a783
-- title:
--   Inst: weight eq prod
-- statement:
--   The Inst construction uses the weight eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L59-L72
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L59-L72

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.weight_eq_prod (p : Fin n → ℝ) :
    ∀ (d : ℕ) (j : Fin n) (τ : I.Tr d j) (δ : ℕ),
      I.weight p d j τ = ((I.verts d j τ δ).map fun v => p v.1).prod
  := by sorry
