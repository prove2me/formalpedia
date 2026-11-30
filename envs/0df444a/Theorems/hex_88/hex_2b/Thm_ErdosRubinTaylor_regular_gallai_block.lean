-- Prove2me | Theorems.hex_88.hex_2b.Thm_ErdosRubinTaylor_regular_gallai_block
-- name    : ErdosRubinTaylor.regular_gallai_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:09.419157+00:00
-- url     : https://prove2.me/theorems/882b5886-cc0c-5807-99e1-8534921e7226
-- title:
--   Erdos Rubin Taylor: regular gallai block
-- statement:
--   A connected Gallai set in which all degrees are at most `k`, and all vertices other than
--   `y` have degree exactly `k`, induces a complete graph or an odd cycle.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ERTGallai.lean#L385-L472
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ERTGallai.lean#L385-L472

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]

theorem ErdosRubinTaylor.regular_gallai_block (G : SimpleGraph V) (k : ℕ) : ∀ n, ∀ T : Set V, ∀ y : V,
    T.ncard = n → SConn G T → Gallai G T → (∀ v ∈ T, dIn G T v ≤ k) →
    (∀ v ∈ T, v ≠ y → dIn G T v = k) →
    IsCliqueOn G T ∨ ∃ m, Odd m ∧ Nonempty (G.induce T ≃g cycleGraph m) := by sorry
