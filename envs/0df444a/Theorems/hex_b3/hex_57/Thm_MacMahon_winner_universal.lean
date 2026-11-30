-- Prove2me | Theorems.hex_b3.hex_57.Thm_MacMahon_winner_universal
-- name    : MacMahon.winner_universal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:40:52.172063+00:00
-- url     : https://prove2.me/theorems/b35752d7-c63a-5c00-ab14-314f4af2da2d
-- title:
--   Mac Mahon: winner universal
-- statement:
--   Every known set has an explicit eight-cube construction for every target.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Witness.lean#L16-L23
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Witness.lean#L16-L23

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_04.hex_94.Def_MacMahon_WitnessData
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.winner_universal (b : Fin 10) : Universal (winner b) := by sorry
