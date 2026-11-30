-- Prove2me | Theorems.hex_75.hex_5e.Thm_NUS_mem_rectangle_of_liveLabels_eq_pair
-- name    : NUS.mem_rectangle_of_liveLabels_eq_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:49.133538+00:00
-- url     : https://prove2.me/theorems/755eb97d-b9d0-5018-8329-8cbea9f8a015
-- title:
--   NUS: mem rectangle of live Labels eq pair
-- statement:
--   The NUS construction uses the mem rectangle of live Labels eq pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L518-L541
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L518-L541

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.mem_rectangle_of_liveLabels_eq_pair {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} (_hij : i ≠ j) {t : Sym2 (Fin n)}
    (ht : liveLabels B t = {i, j}) :
    t ∈ MinimalNUS.rectangle (B.block i) (B.block j) := by sorry
