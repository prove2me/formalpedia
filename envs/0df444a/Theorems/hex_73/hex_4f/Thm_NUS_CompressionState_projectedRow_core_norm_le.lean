-- Prove2me | Theorems.hex_73.hex_4f.Thm_NUS_CompressionState_projectedRow_core_norm_le
-- name    : NUS.CompressionState.projectedRow_core_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:20:45.007049+00:00
-- url     : https://prove2.me/theorems/734f5c75-9216-40b9-991d-7948c6acb63c
-- title:
--   Compression State: projected Row core norm le
-- statement:
--   Equation (4.1), quantitatively: the core-supported error in every raw departing
--   row has norm at most `4M` (in fact this holds for every collision row).
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L617-L641
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L617-L641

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

theorem NUS.CompressionState.projectedRow_core_norm_le (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (t : Sym2 (Fin n)) :
    ∑ c : C, |st.projectedRow t (Sum.inl c)| ≤ 4 * M := by sorry
