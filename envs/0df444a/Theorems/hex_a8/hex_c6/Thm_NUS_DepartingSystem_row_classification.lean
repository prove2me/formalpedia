-- Prove2me | Theorems.hex_a8.hex_c6.Thm_NUS_DepartingSystem_row_classification
-- name    : NUS.DepartingSystem.row_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:27:47.191048+00:00
-- url     : https://prove2.me/theorems/a8c6bebb-f3f5-4c05-bbc9-22418aa0795e
-- title:
--   Departing System: row classification
-- statement:
--   The Departing System construction uses the row classification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1727-L1734
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1727-L1734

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

theorem NUS.DepartingSystem.row_classification (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V) :
    IsUnitRelation (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) ∨
      IsEasyDeparture e.1.1 e.1.2 (D.liveType e) ∨
      IsProperDeparture e.1.1 e.1.2 (D.liveType e) := by sorry
