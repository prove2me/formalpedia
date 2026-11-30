-- Prove2me | Theorems.hex_68.hex_2a.Thm_NUS_CompressionState_live_norm_uvec_le
-- name    : NUS.CompressionState.live_norm_uvec_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:02.662697+00:00
-- url     : https://prove2.me/theorems/682ae9fd-02a0-4a8e-a623-70bad327989c
-- title:
--   Compression State: live norm uvec le
-- statement:
--   The live part of an incidence vector has `ℓ1`-norm at most two, even when
--   one or both physical endpoints already belong to the core.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L660-L673
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L660-L673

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

theorem NUS.CompressionState.live_norm_uvec_le (st : CompressionState S P C V) (t : Sym2 (Fin n)) :
    ∑ v : V, |st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inr v)| ≤ 2 := by sorry
