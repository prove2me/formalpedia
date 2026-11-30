-- Prove2me | Theorems.hex_cf.hex_a0.Thm_NUS_initialCompressionState_coreBound
-- name    : NUS.initialCompressionState_coreBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:24:13.032381+00:00
-- url     : https://prove2.me/theorems/cfa0f905-ea3d-5d45-87b4-990b99569e54
-- title:
--   NUS: initial Compression State core Bound
-- statement:
--   The NUS construction uses the initial Compression State core Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L768-L771
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L768-L771

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.initialCompressionState_coreBound {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) : (initialCompressionState S P).CoreBound 0 := by sorry
