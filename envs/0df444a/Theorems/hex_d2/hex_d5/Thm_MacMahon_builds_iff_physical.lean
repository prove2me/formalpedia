-- Prove2me | Theorems.hex_d2.hex_d5.Thm_MacMahon_builds_iff_physical
-- name    : MacMahon.builds_iff_physical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:33:27.992146+00:00
-- url     : https://prove2.me/theorems/d2d54abb-e3c2-4df7-b1e2-b72a646b5361
-- title:
--   Mac Mahon: builds iff physical
-- statement:
--   Corner matching is exactly matching the exposed faces by proper rotations.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Geometry.lean#L175-L179
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Geometry.lean#L175-L179

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.builds_iff_physical (a : Inventory) (i j : Label) (h : i ≠ j) :
    Builds a (i,j) ↔ PhysicalBuilds a (i,j) := by sorry
