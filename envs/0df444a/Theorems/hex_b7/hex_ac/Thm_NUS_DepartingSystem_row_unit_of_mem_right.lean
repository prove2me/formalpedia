-- Prove2me | Theorems.hex_b7.hex_ac.Thm_NUS_DepartingSystem_row_unit_of_mem_right
-- name    : NUS.DepartingSystem.row_unit_of_mem_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:20:58.806533+00:00
-- url     : https://prove2.me/theorems/b7ac36eb-6ed3-57c6-bae0-1c6ac05b4494
-- title:
--   Departing System: row unit of mem right
-- statement:
--   The Departing System construction uses the row unit of mem right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1736-L1745
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1736-L1745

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

theorem NUS.DepartingSystem.row_unit_of_mem_right (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.2 ∈ D.liveType e) :
    IsUnitRelation (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by sorry
