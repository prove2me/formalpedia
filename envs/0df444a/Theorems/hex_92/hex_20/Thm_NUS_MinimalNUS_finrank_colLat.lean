-- Prove2me | Theorems.hex_92.hex_20.Thm_NUS_MinimalNUS_finrank_colLat
-- name    : NUS.MinimalNUS.finrank_colLat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:22:21.365486+00:00
-- url     : https://prove2.me/theorems/9220abc0-d9fc-45d9-b711-8b7ea0011265
-- title:
--   Minimal NUS: finrank col Lat
-- statement:
--   The Minimal NUS construction uses the finrank col Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L194-L217
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L194-L217

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.finrank_colLat {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) : Module.finrank ℤ (S.colLat P) = n - 1 := by sorry
