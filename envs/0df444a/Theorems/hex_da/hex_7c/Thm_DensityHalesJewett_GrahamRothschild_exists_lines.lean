-- Prove2me | Theorems.hex_da.hex_7c.Thm_DensityHalesJewett_GrahamRothschild_exists_lines
-- name    : DensityHalesJewett.GrahamRothschild.exists_lines
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:30.357178+00:00
-- url     : https://prove2.me/theorems/da7c2850-0beb-588e-9c04-e53eb3f764d8
-- title:
--   Graham Rothschild: exists lines
-- statement:
--   **Graham--Rothschild for lines**: beyond a dimension depending only on the alphabet, the
--   number of colours and `m`, every colouring of the lines of a cube is constant on the lines of some
--   `m`-dimensional combinatorial subspace.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L118-L136
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/GrahamRothschild.lean#L118-L136

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}

theorem DensityHalesJewett.GrahamRothschild.exists_lines (α : Type*) [Finite α] [Nonempty α] (C : Type*) [Finite C] [Nonempty C]
    (m : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ χ : Combinatorics.Line α (Fin n) → C,
      ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
        ∃ c, ∀ l : Combinatorics.Line α (Fin m), χ (composeLine V l) = c := by sorry
