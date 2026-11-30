-- Prove2me | Theorems.hex_c5.hex_bb.Thm_NUS_DepartingSystem_row_unit_of_mem_left
-- name    : NUS.DepartingSystem.row_unit_of_mem_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:44.74706+00:00
-- url     : https://prove2.me/theorems/c5bb58aa-b1d6-47c9-ac27-b3851e413aba
-- title:
--   Departing System: row unit of mem left
-- statement:
--   The Departing System construction uses the row unit of mem left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1747-L1756
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1747-L1756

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

theorem NUS.DepartingSystem.row_unit_of_mem_left (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.1 ∈ D.liveType e) :
    IsUnitRelation (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by sorry
