-- Prove2me | Theorems.hex_a0.hex_4d.Thm_GraphBlocks_degree_choosable_iff_blocks
-- name    : GraphBlocks.degree_choosable_iff_blocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:36:43.425523+00:00
-- url     : https://prove2.me/theorems/a04dafb0-430a-5f16-97a3-8ce0549e9bb9
-- title:
--   Graph Blocks: degree choosable iff blocks
-- statement:
--   **Erdős–Rubin–Taylor (1979), Borodin (1977), block form.** A finite connected graph is
--   degree-choosable if and only if some block of it is neither complete nor an odd cycle.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L620-L625
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L620-L625

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor

theorem GraphBlocks.degree_choosable_iff_blocks [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ B : Set V, IsBlock G B ∧ ¬ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce B ≃g cycleGraph n) := by sorry
