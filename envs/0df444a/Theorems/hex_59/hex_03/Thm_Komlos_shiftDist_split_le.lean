-- Prove2me | Theorems.hex_59.hex_03.Thm_Komlos_shiftDist_split_le
-- name    : Komlos.shiftDist_split_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:00:57.519796+00:00
-- url     : https://prove2.me/theorems/5903aca6-e8c0-48aa-89a0-1387103acfa7
-- title:
--   Komlos: shift Dist split le
-- statement:
--   Claim 3.2: splitting does not increase shift distances in directions coming from `E`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L178-L182
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L178-L182

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]

theorem Komlos.shiftDist_split_le {P : E →₀ ℝ} (hP : IsDist P) (u v : E) :
    shiftDist (split v P) ((u, 0) : E × ℝ) ≤ shiftDist P u := by sorry
