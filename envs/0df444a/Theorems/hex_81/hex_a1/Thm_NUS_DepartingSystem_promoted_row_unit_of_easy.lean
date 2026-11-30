-- Prove2me | Theorems.hex_81.hex_a1.Thm_NUS_DepartingSystem_promoted_row_unit_of_easy
-- name    : NUS.DepartingSystem.promoted_row_unit_of_easy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:56.985775+00:00
-- url     : https://prove2.me/theorems/81a1aa41-4980-5054-b4e9-82378865c0e2
-- title:
--   Departing System: promoted row unit of easy
-- statement:
--   An easy departing row whose label is promoted is an actual unit row in the
--   promoted state, with the original collision vector retained as its witness.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1819-L1833
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1819-L1833

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.DepartingSystem.promoted_row_unit_of_easy (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (heasy : IsEasyDeparture e.1.1 e.1.2 (D.liveType e))
    (T : Finset V) (hiT : e.1.1 ∉ T) (hjT : e.1.2 ∈ T) :
    IsUnitRelation (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by sorry
