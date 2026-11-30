-- Prove2me | Theorems.hex_d2.hex_44.Thm_Komlos_overlap_eq_one_sub_tvDist
-- name    : Komlos.overlap_eq_one_sub_tvDist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:13:24.943858+00:00
-- url     : https://prove2.me/theorems/d2448de0-0980-4542-a35b-bcedbeaa8269
-- title:
--   Komlos: overlap eq one sub tv Dist
-- statement:
--   The Komlos construction uses the overlap eq one sub tv Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L59-L68
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean#L59-L68

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.overlap_eq_one_sub_tvDist {P Q : E →₀ ℝ} (hP : IsDist P) (hQ : IsDist Q) :
    overlap P Q = 1 - tvDist P Q := by sorry
