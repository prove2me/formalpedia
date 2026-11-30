-- Prove2me | Theorems.hex_73.hex_ca.Thm_Erdos274_CyclotomicBlock_cyclotomic_block_index
-- name    : Erdos274.CyclotomicBlock.cyclotomic_block_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:21.306141+00:00
-- url     : https://prove2.me/theorems/73ca6756-a6e4-4ad1-b8e9-053dfb89661c
-- title:
--   Cyclotomic Block: cyclotomic block index
-- statement:
--   **(CB), the cyclotomic block lemma, in index form.**  If `H` is solvable
--   with no nontrivial `p′`-quotient and `Y < H` has `p ∤ [H : Y]`, then some
--   prime `q ≠ p` dividing `|H|` has `q^{ord_p q} ∣ [H : Y]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L143-L293
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L143-L293

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]
variable [Finite H]

theorem Erdos274.CyclotomicBlock.cyclotomic_block_index [Group.IsSolvable H] {p : ℕ} [Fact p.Prime]
    (hres : IsPResidual p H) {Y : Subgroup H} (hY : Y ≠ ⊤) (hpY : ¬ p ∣ Y.index) :
    ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card H ∧ q ^ orderOf (q : ZMod p) ∣ Y.index := by sorry
