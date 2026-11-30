-- Prove2me | Theorems.hex_81.hex_56.Thm_NUS_DepartingSystem_promoted_row_core_norm_le_eight_mul
-- name    : NUS.DepartingSystem.promoted_row_core_norm_le_eight_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:12.041446+00:00
-- url     : https://prove2.me/theorems/81569deb-2cc1-5b21-baa5-2d878c5b5e63
-- title:
--   Departing System: promoted row core norm le eight mul
-- statement:
--   The promoted easy row also satisfies the round's uniform `8M` core budget.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1855-L1861
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1855-L1861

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

theorem NUS.DepartingSystem.promoted_row_core_norm_le_eight_mul (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (T : Finset V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M) :
    ∑ c : Sum C {v : V // v ∈ T},
      |(st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inl c)|
        ≤ 8 * M := by sorry
