-- Prove2me | Theorems.hex_6b.hex_bc.Thm_VerifiedHAMT_mapsTo_insert_of_ne
-- name    : VerifiedHAMT.mapsTo_insert_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T07:36:03.584727+00:00
-- url     : https://prove2.me/theorems/6bbcfffd-c9bb-46a1-8505-b2e1a71c85c7
-- title:
--   Verified HAMT: maps To insert of ne
-- statement:
--   The Verified HAMT construction uses the maps To insert of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/InsertProofs.lean#L360-L364
-- source:
--   https://github.com/verse-lab/VerifiedHAMT/blob/244601f8deb02c0d6d8f855bebc4bbe368ad0c98/VerifiedHAMT/InsertProofs.lean#L360-L364

module
public import Definitions.hex_c8.hex_62.Def_VerifiedHAMT_Insert
public import Definitions.hex_a7.hex_2b.Def_VerifiedHAMT_Size
public import Definitions.hex_5a.hex_0d.Def_VerifiedHAMT_Util
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Init.Data.Array.Basic
import all Init.Data.Array.Basic
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open Lean.PersistentHashMap
variable {α : Type u} {β : Type v}

theorem VerifiedHAMT.mapsTo_insert_of_ne [BEq α] [LawfulBEq α] [Hashable α]
    (map : Lean.PersistentHashMap α β) (wf : Valid map) (hu : Unique map.root)
    (key q : α) (value w : β) (hne : q ≠ key) :
    MapsTo q w (insert map key value) ↔ MapsTo q w map := by sorry
