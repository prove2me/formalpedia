-- Prove2me | Theorems.hex_5b.hex_f6.Thm_NUS_MinimalNUS_sum_eq_zero_of_mem_colLat
-- name    : NUS.MinimalNUS.sum_eq_zero_of_mem_colLat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:55.733473+00:00
-- url     : https://prove2.me/theorems/5bf67a91-98ab-4cdc-9d81-a1a22b91367c
-- title:
--   Minimal NUS: sum eq zero of mem col Lat
-- statement:
--   Every element of the collision lattice has coordinate sum zero.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L73-L83
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L73-L83

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.sum_eq_zero_of_mem_colLat {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) {w : Fin n → ℤ} (hw : w ∈ S.colLat P) : ∑ k, w k = 0 := by sorry
