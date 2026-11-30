-- Prove2me | Theorems.hex_55.hex_9a.Thm_NUS_CompressionState_isEdgeRow_symm
-- name    : NUS.CompressionState.isEdgeRow_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:43.206877+00:00
-- url     : https://prove2.me/theorems/559ab85e-fad7-4014-a6a0-4d9d2feaa151
-- title:
--   Compression State: is Edge Row symm
-- statement:
--   The Compression State construction uses the is Edge Row symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2077-L2107
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2077-L2107

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.isEdgeRow_symm {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (x y : Option V) :
    st.IsEdgeRow r x y → st.IsEdgeRow (-r) y x := by sorry
