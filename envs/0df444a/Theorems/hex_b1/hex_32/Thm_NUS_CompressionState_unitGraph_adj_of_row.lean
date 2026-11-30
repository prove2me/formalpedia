-- Prove2me | Theorems.hex_b1.hex_32.Thm_NUS_CompressionState_unitGraph_adj_of_row
-- name    : NUS.CompressionState.unitGraph_adj_of_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:42.890274+00:00
-- url     : https://prove2.me/theorems/b1326ff7-36c2-4ee9-ae3a-2d14f62cd62f
-- title:
--   Compression State: unit Graph adj of row
-- statement:
--   The Compression State construction uses the unit Graph adj of row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2120-L2128
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2120-L2128

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.unitGraph_adj_of_row {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V) {R : ℤ}
    {r : Fin n → ℤ} (hr : r ∈ S.colLat P)
    (hR : (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R)
    {x y : Option V} (hxy : x ≠ y) (hedge : st.IsEdgeRow r x y) :
    (st.unitGraph R).Adj x y := by sorry
