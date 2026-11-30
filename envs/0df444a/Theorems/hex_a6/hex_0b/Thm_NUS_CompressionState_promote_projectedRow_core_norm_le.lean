-- Prove2me | Theorems.hex_a6.hex_0b.Thm_NUS_CompressionState_promote_projectedRow_core_norm_le
-- name    : NUS.CompressionState.promote_projectedRow_core_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:33.245716+00:00
-- url     : https://prove2.me/theorems/a60b1557-2d61-5665-a643-6057e0e1d18c
-- title:
--   Compression State: promote projected Row core norm le
-- statement:
--   A raw collision row remains quantitatively bounded after an arbitrary promotion:
--   at most four old live coefficients can have moved into the core.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L993-L1019
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L993-L1019

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.promote_projectedRow_core_norm_le {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) {M : ℤ}
    (hM : st.CoreBound M) (t : Sym2 (Fin n)) :
    ∑ c : Sum C {v : V // v ∈ T},
        |(st.promote T).basis.repr (Submodule.Quotient.mk (S.rho P t))
          (Sum.inl c)| ≤ 4 * M + 4 := by sorry
