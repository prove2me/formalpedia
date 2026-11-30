-- Prove2me | Theorems.hex_70.hex_7f.Thm_NUS_CompressionState_pivot_repr_eq_of_zero
-- name    : NUS.CompressionState.pivot_repr_eq_of_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:13:25.476802+00:00
-- url     : https://prove2.me/theorems/707ffed7-ac39-441b-8e69-b28e2769f83c
-- title:
--   Compression State: pivot repr eq of zero
-- statement:
--   A row with zero coefficient at the eliminated leaf is unchanged in every
--   surviving coordinate.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1372-L1394
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1372-L1394

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.pivot_repr_eq_of_zero {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (hr : r ∈ S.colLat P) (v : V)
    (parent : Option {u : V // u ≠ v})
    (hy : st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr v) = 1)
    (hlive : ∀ u : {u : V // u ≠ v},
      st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr u.1) =
        if parent = some u then -1 else 0)
    (q : Fin n → ℤ)
    (hqv : st.basis.repr (Submodule.Quotient.mk q) (Sum.inr v) = 0) :
    (∀ c : C, (st.pivot r hr v parent hy hlive).basis.repr
      (Submodule.Quotient.mk q) (Sum.inl c) =
        st.basis.repr (Submodule.Quotient.mk q) (Sum.inl c)) ∧
    ∀ u : {u : V // u ≠ v},
      (st.pivot r hr v parent hy hlive).basis.repr
        (Submodule.Quotient.mk q) (Sum.inr u) =
        st.basis.repr (Submodule.Quotient.mk q) (Sum.inr u.1) := by sorry
