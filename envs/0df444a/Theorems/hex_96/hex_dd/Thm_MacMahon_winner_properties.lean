-- Prove2me | Theorems.hex_96.hex_dd.Thm_MacMahon_winner_properties
-- name    : MacMahon.winner_properties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:43.367452+00:00
-- url     : https://prove2.me/theorems/96dd3da9-a03b-594e-8312-2e1003b9f655
-- title:
--   Mac Mahon: winner properties
-- statement:
--   The Mac Mahon construction uses the winner properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L39-L42
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Partitions.lean#L39-L42

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem MacMahon.winner_properties : ∀ b : Fin 10,
    DiagonalZero (winner b) ∧ total (winner b) = 12 ∧ ∀ p, winner b p ≤ 1 := by sorry
