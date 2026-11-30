-- Prove2me | Theorems.hex_cf.hex_68.Thm_NUS_DepartingSystem_row_sub_core_norm_le
-- name    : NUS.DepartingSystem.row_sub_core_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:33.162163+00:00
-- url     : https://prove2.me/theorems/cf680a7b-7d0f-43ca-acd9-5187d20075d6
-- title:
--   Departing System: row sub core norm le
-- statement:
--   The core part of a same-type difference costs at most `8M`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1791-L1815
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1791-L1815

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

theorem NUS.DepartingSystem.row_sub_core_norm_le (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (D : DepartingSystem P st.blocks)
    (e e' : OrderedDistinct V) :
    ∑ c : C, |st.basis.repr
      (Submodule.Quotient.mk (D.row e - D.row e')) (Sum.inl c)| ≤ 8 * M := by sorry
