-- Prove2me | Theorems.hex_5d.hex_9d.Thm_NUS_CompressionState_live_coord_uvec
-- name    : NUS.CompressionState.live_coord_uvec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:20:53.807047+00:00
-- url     : https://prove2.me/theorems/5d9dac54-15cc-4996-a144-f54340016f17
-- title:
--   Compression State: live coord uvec
-- statement:
--   The Compression State construction uses the live coord uvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L643-L656
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L643-L656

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

theorem NUS.CompressionState.live_coord_uvec (st : CompressionState S P C V) (t : Sym2 (Fin n)) (v : V) :
    st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inr v) =
      ((liveLabels st.blocks t).count v : ℤ) := by sorry
