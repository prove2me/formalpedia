-- Prove2me | Theorems.hex_bf.hex_29.Thm_NUS_CompressionState_exists_unitGraph_neighbor
-- name    : NUS.CompressionState.exists_unitGraph_neighbor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:34.954542+00:00
-- url     : https://prove2.me/theorems/bf29b236-6c6e-4810-a5a9-df7b18636d44
-- title:
--   Compression State: exists unit Graph neighbor
-- statement:
--   Each abstract unit relation supplies an edge of the proof-relevant unit graph.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2196-L2222
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2196-L2222

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_unitGraph_neighbor {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {R : ℤ} (r : Fin n → ℤ)
    (hr : r ∈ S.colLat P)
    (hR : (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R)
    (hu : IsUnitRelation
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u))) :
    ∃ x y : Option V, (st.unitGraph R).Adj x y := by sorry
