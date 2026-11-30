-- Prove2me | Theorems.hex_78.hex_46.Thm_NUS_CompressionState_pivot_core_coord_row
-- name    : NUS.CompressionState.pivot_core_coord_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:01.963484+00:00
-- url     : https://prove2.me/theorems/7846013f-3838-517e-bf23-9e9787856349
-- title:
--   Compression State: pivot core coord row
-- statement:
--   Coordinate update for an arbitrary ambient row under a pivot.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1328-L1347
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1328-L1347

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.pivot_core_coord_row {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (hr : r ∈ S.colLat P) (v : V)
    (parent : Option {u : V // u ≠ v})
    (hy : st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr v) = 1)
    (hlive : ∀ u : {u : V // u ≠ v},
      st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr u.1) =
        if parent = some u then -1 else 0)
    (q : Fin n → ℤ) (c : C) :
    (st.pivot r hr v parent hy hlive).basis.repr
        (Submodule.Quotient.mk q) (Sum.inl c) =
      st.basis.repr (Submodule.Quotient.mk q) (Sum.inl c) -
        st.basis.repr (Submodule.Quotient.mk q) (Sum.inr v) *
          st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c) := by sorry
