-- Prove2me | Theorems.hex_d3.hex_4c.Thm_NUS_CompressionState_core_norm_uvec_le
-- name    : NUS.CompressionState.core_norm_uvec_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:49.763784+00:00
-- url     : https://prove2.me/theorems/d34c5464-50e6-5cf0-b7ba-0a2a07c1d246
-- title:
--   Compression State: core norm uvec le
-- statement:
--   The core part of the image of a two-index incidence vector has norm at most
--   `2M`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L587-L613
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L587-L613

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.CompressionState.core_norm_uvec_le (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (t : Sym2 (Fin n)) :
    ∑ c : C,
        |st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inl c)| ≤ 2 * M := by sorry
