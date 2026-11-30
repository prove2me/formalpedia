-- Prove2me | Theorems.hex_a7.hex_ae.Thm_NUS_CompressionState_coreBound_nonneg
-- name    : NUS.CompressionState.coreBound_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:18:49.603611+00:00
-- url     : https://prove2.me/theorems/a7ae3375-6765-45da-9648-9376d9b32eed
-- title:
--   Compression State: core Bound nonneg
-- statement:
--   The Compression State construction uses the core Bound nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L579-L583
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L579-L583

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

theorem NUS.CompressionState.coreBound_nonneg (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) : 0 ≤ M := by sorry
