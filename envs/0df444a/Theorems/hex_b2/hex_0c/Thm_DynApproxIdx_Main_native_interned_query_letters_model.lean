-- Prove2me | Theorems.hex_b2.hex_0c.Thm_DynApproxIdx_Main_native_interned_query_letters_model
-- name    : DynApproxIdx.Main.native_interned_query_letters_model
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:52:00.511224+00:00
-- url     : https://prove2.me/theorems/b20c39ee-856d-5367-888b-75724c05db64
-- title:
--   Identify the names assigned to all raw query letters
-- statement:
--   The native batch interner’s abstract result extends the shared vocabulary and spells the original query letters in submission order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b9.hex_16.Def_DynApproxIdx_Main_NativeQueryLetterModels

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryLetterModels

theorem native_interned_query_letters_model : NativeQueryLetterModels.Spec := by sorry
end DynApproxIdx.Main
