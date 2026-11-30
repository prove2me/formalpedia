-- Prove2me | Theorems.hex_cc.hex_c6.Thm_NUS_CompressionState_pivot_coreBound
-- name    : NUS.CompressionState.pivot_coreBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:14:48.070177+00:00
-- url     : https://prove2.me/theorems/ccc6c18e-9097-4c49-9770-8c91cedb4f94
-- title:
--   Compression State: pivot core Bound
-- statement:
--   One unit substitution adds at most the core norm of its pivot row.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1397-L1432
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1397-L1432

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.pivot_coreBound {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (hr : r ∈ S.colLat P) (v : V)
    (parent : Option {u : V // u ≠ v})
    (hy : st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr v) = 1)
    (hlive : ∀ u : {u : V // u ≠ v},
      st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr u.1) =
        if parent = some u then -1 else 0)
    {M R : ℤ} (hM : st.CoreBound M)
    (hR : ∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)| ≤ R) :
    (st.pivot r hr v parent hy hlive).CoreBound (M + R) := by sorry
