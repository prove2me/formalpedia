-- Prove2me | Theorems.hex_b3.hex_ec.Thm_MacMahon_every_corner
-- name    : MacMahon.every_corner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:11.346156+00:00
-- url     : https://prove2.me/theorems/b3ec9aaa-8335-5886-9de3-b3141337a788
-- title:
--   Mac Mahon: every corner
-- statement:
--   The Mac Mahon construction uses the every corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L13-L14
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L13-L14

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.every_corner : ∀ c : Corner, ∃ i j : Label, i ≠ j ∧
    ∃ k : Slot, cornerAt i j k = c := by sorry
