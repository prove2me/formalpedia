-- Prove2me | Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
-- name    : NUS.liveLabels_departing_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:17:40.53052+00:00
-- url     : https://prove2.me/theorems/9111811b-2bcb-5f96-a5ee-783097245226
-- title:
--   NUS: live Labels departing ne
-- statement:
--   The NUS construction uses the live Labels departing ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L543-L548
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L543-L548

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.liveLabels_departing_ne {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} (hij : i ≠ j) {t : Sym2 (Fin n)}
    (hout : t ∉ MinimalNUS.rectangle (B.block i) (B.block j)) :
    liveLabels B t ≠ {i, j} := by sorry
