-- Prove2me | Theorems.hex_b8.hex_ab.Thm_Erdos274_CyclotomicBlock_exists_conj_mem_of_not_dvd
-- name    : Erdos274.CyclotomicBlock.exists_conj_mem_of_not_dvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:15.720449+00:00
-- url     : https://prove2.me/theorems/b8ab871a-05e8-4ff3-b822-2973f4a4a0fb
-- title:
--   Cyclotomic Block: exists conj mem of not dvd
-- statement:
--   **A `p`-group conjugates into a subgroup of `p′`-index**: `Q` fixes a point
--   `gY` of `H/Y`, since `p ∤ |H/Y|`, and then `g⁻¹Qg ≤ Y`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L124-L138
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L124-L138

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

theorem Erdos274.CyclotomicBlock.exists_conj_mem_of_not_dvd {p : ℕ} [Fact p.Prime] {Q Y : Subgroup H}
    (hQ : IsPGroup p Q) (hpY : ¬ p ∣ Y.index) : ∃ g : H, ∀ x ∈ Q, g⁻¹ * x * g ∈ Y := by sorry
